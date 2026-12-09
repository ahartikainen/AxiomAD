import NativeScalarGraphSymbolic
import NativeTraceBinding

/-! Verifier-owned lowering from symbolic output expressions to chronological
raw arithmetic rows. The prefix is [inputs, directions, 0, 1, 2]. The code
is a deliberately simple reference (expression trees are not CSE'd). -/
namespace AxiomADResearch.NativeScalarGraphCompiler
open NativeScalarGraphSymbolic NativeScalarGraphReal NativeTraceBudget
open NativeTraceBinding NativeArithmeticTrace NativeSignedError
open Aeneas Aeneas.Std Result native_guards

structure CodeRow where
  op : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Inhabited, Repr

/-- The result register and every intermediate register are allocated by the
compiler, never selected by the trace producer. -/
def lower (e : Expr n) (start : Nat) : List CodeRow × Nat :=
  match e with
  | .input i => ([], i.val)
  | .constant c => ([], n+c.val)
  | .apply op a b c =>
    let ra := lower a start
    let rb := lower b (start+ra.1.length)
    let rc := lower c (start+ra.1.length+rb.1.length)
    (ra.1++rb.1++rc.1++[⟨op.val,ra.2,rb.2,rc.2⟩], start+ra.1.length+rb.1.length+rc.1.length)

def allRows (p : Nat → CodeRow → Prop) (s : Nat) : List CodeRow → Prop
  | [] => True
  | r::rs => p s r ∧ allRows p (s+1) rs

theorem allRows_append (p : Nat → CodeRow → Prop) (s : Nat) (a b : List CodeRow) :
    allRows p s (a++b) ↔ allRows p s a ∧ allRows p (s+a.length) b := by
  induction a generalizing s with
  | nil => simp [allRows]
  | cons r rs ih =>
    simp only [List.cons_append,allRows,List.length_cons,ih]
    rw [show s + (rs.length+1) = s+1+rs.length by omega]
    exact and_assoc.symm

theorem allRows_index (p : Nat → CodeRow → Prop) (s : Nat) (rs : List CodeRow) :
    allRows p s rs ↔ ∀ k, (h : k < rs.length) → p (s+k) rs[k] := by
  induction rs generalizing s with
  | nil => simp [allRows]
  | cons r rs ih =>
    rw [allRows,ih]
    constructor
    · rintro ⟨hr,hs⟩ k hk
      cases k with
      | zero => simpa using hr
      | succ k => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs k (by simpa using hk)
    · intro h
      refine ⟨?_,?_⟩
      · exact h 0 (by simp)
      · intro k hk
        have hh := h (k+1) (by simpa using hk)
        change p (s+(k+1)) rs[k] at hh
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

def rowLayout (s : Nat) (r : CodeRow) : Prop :=
  r.op ≤ 8 ∧ r.a < s ∧ r.b < s ∧ r.c < s

def rowMeaning (v : Nat → ℝ) (s : Nat) (r : CodeRow) : Prop :=
  v s = realOp r.op (v r.a) (v r.b) (v r.c)

def prefixMeaning (x : Env n) (v : Nat → ℝ) : Prop :=
  (∀ i : Fin n, v i.val = x i) ∧ (∀ c : Fin 3, v (n+c.val) = (c.val : ℝ))

theorem lower_layout (e : Expr n) (s : Nat) (hs : n+3 ≤ s) :
    allRows rowLayout s (lower e s).1 ∧ (lower e s).2 < s+(lower e s).1.length := by
  induction e generalizing s with
  | input i => simp [lower,allRows]; omega
  | constant c => simp [lower,allRows]; omega
  | apply op a b c ia ib ic =>
    have ha := ia s hs
    have hb := ib (s+(lower a s).1.length) (by omega)
    have hc := ic (s+(lower a s).1.length+(lower b (s+(lower a s).1.length)).1.length) (by omega)
    simp only [lower]
    simp only [allRows_append,List.length_append,allRows,List.length_cons,List.length_nil,and_true]
    refine ⟨⟨⟨⟨ha.1,?_⟩,?_⟩,?_⟩,?_⟩
    · exact hb.1
    · simpa only [Nat.add_assoc] using hc.1
    · simp only [rowLayout]
      exact ⟨by omega,by omega,by omega,by omega⟩
    · omega

theorem lower_sound (e : Expr n) (s : Nat) (x : Env n) (v : Nat → ℝ)
    (hp : prefixMeaning x v) (hr : allRows (rowMeaning v) s (lower e s).1) :
    v (lower e s).2 = denote x e := by
  induction e generalizing s with
  | input i => exact hp.1 i
  | constant c => exact hp.2 c
  | apply op a b c ia ib ic =>
    simp only [lower,allRows_append,List.length_append,allRows,and_true] at hr ⊢
    obtain ⟨⟨⟨ha,hb⟩,hc⟩,hl⟩ := hr
    unfold rowMeaning at hl
    simp only [← Nat.add_assoc] at hl hc
    rw [hl,ia _ ha,ib _ hb,ic _ hc]
    rfl

/-- A deterministic output ordering; repeated registers are preserved. -/
def lowerMany (es : List (Expr n)) (s : Nat) : List CodeRow × List Nat :=
  match es with
  | [] => ([],[])
  | e::rest =>
    let r := lower e s
    let rs := lowerMany rest (s+r.1.length)
    (r.1++rs.1,r.2::rs.2)

theorem lowerMany_layout (es : List (Expr n)) (s : Nat) (hs : n+3 ≤ s) :
    allRows rowLayout s (lowerMany es s).1 ∧
      ∀ i ∈ (lowerMany es s).2, i < s+(lowerMany es s).1.length := by
  induction es generalizing s with
  | nil => simp [lowerMany,allRows]
  | cons e es ih =>
    have he := lower_layout e s hs
    have ht := ih (s+(lower e s).1.length) (by omega)
    simp only [lowerMany,allRows_append,List.length_append,List.mem_cons]
    refine ⟨⟨he.1,ht.1⟩,?_⟩
    intro i hi
    rcases hi with rfl | hi
    · omega
    · have h := ht.2 i hi
      omega

theorem lowerMany_sound (es : List (Expr n)) (s : Nat) (x : Env n) (v : Nat → ℝ)
    (hp : prefixMeaning x v) (hr : allRows (rowMeaning v) s (lowerMany es s).1) :
    (lowerMany es s).2.map v = es.map (denote x) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [lowerMany,allRows_append] at hr
    simp only [lowerMany,List.map_cons]
    rw [lower_sound e s x v hp hr.1,ih _ hr.2]

/-- Inputs occupy the first k registers and direction words the next k.
The normalized tape specifies the output independently of the candidate. -/
def inputExpr (k : Nat) : SEnv (k+k) k := fun i => .input ⟨i.val,by omega⟩
def directionExpr (k : Nat) : SEnv (k+k) k := fun i => .input ⟨k+i.val,by omega⟩

def outputs (t : Tape k m) (output : Fin m) : List (Expr (k+k)) :=
  let v := inputExpr k
  let d := directionExpr k
  [symEval t v output,symForward t v d output] ++
    List.ofFn (symGradient t v output) ++ List.ofFn (symHvp t v d output)

/-- [value, directional derivative, gradient (input order), HVP (input order)]. -/
noncomputable def targets (t : Tape k m) (output : Fin m) (x d : Env k) : List ℝ :=
  [eval t x output,forward t x d output] ++ List.ofFn (gradient t x output) ++ List.ofFn (hvp t x d output)

theorem outputs_sound (t : Tape k m) (output : Fin m) (x : Env (k+k)) :
    (outputs t output).map (denote x) =
      targets t output (interpret x (inputExpr k)) (interpret x (directionExpr k)) := by
  simp only [outputs,targets,List.map_append,List.map_cons,List.map_nil,List.map_ofFn]
  have he := congrFun (sym_eval_sound x t (inputExpr k)) output
  have hf := congrFun (sym_forward_sound x t (inputExpr k) (directionExpr k)) output
  change denote x _ = _ at he hf
  rw [he,hf]
  rw [← sym_gradient_sound x t (inputExpr k) output,← sym_hvp_sound x t (inputExpr k) (directionExpr k) output]
  rfl

def compile (t : Tape k m) (output : Fin m) : List CodeRow × List Nat :=
  lowerMany (outputs t output) (k+k+3)

theorem compile_sound (t : Tape k m) (output : Fin m) (x : Env (k+k)) (v : Nat → ℝ)
    (hp : prefixMeaning x v) (hr : allRows (rowMeaning v) (k+k+3) (compile t output).1) :
    (compile t output).2.map v =
      targets t output (interpret x (inputExpr k)) (interpret x (directionExpr k)) := by
  rw [compile,lowerMany_sound _ _ x v hp hr,outputs_sound]

/-- Decode the candidate row representation without narrowing or truncating
any register index. The resulting list must equal the compiler's own code. -/
def codeRow (r : ArithmeticTraceRow) : CodeRow := ⟨r.op.val,r.a.val,r.b.val,r.c.val⟩
def codeRows (rows : Rows) : List CodeRow := rows.val.map codeRow
def outputRegs (indices : Indices) : List Nat := indices.val.map (·.val)

local instance : Inhabited ArithmeticTraceRow := ⟨⟨0#u8,0#usize,0#usize,0#usize⟩⟩

theorem program_meaning (expected : Words) (rows : Rows)
    (hl : allRows rowLayout expected.length (codeRows rows)) :
    allRows (rowMeaning (programExact expected rows)) expected.length (codeRows rows) := by
  rw [allRows_index] at hl ⊢
  intro j hj
  have hk : j < rows.val.length := by simpa [codeRows] using hj
  have h := hl j hj
  have he : (codeRows rows)[j] = codeRow rows.val[j]! := by simp [codeRows,getElem!_pos rows.val j hk]
  rw [he] at h ⊢
  obtain ⟨_,ha,hb,hc⟩ := h
  unfold rowMeaning
  rw [programExact,ite_eq_right (by omega : ¬ expected.length+j < expected.length),
    show expected.length+j-expected.length=j by omega]
  rw [dite_eq_left ⟨ha,hb,hc⟩]
  rfl

def constantWord (c : Fin 3) : U64 :=
  if c.val = 0 then 0#u64 else if c.val = 1 then 4607182418800017408#u64 else 4611686018427387904#u64

theorem constant_word_real (c : Fin 3) : wordReal (constantWord c).val = (c.val : ℝ) := by
  have h : NativeExecutableBudget.wordRat (constantWord c).val = (c.val : ℚ) := by
    fin_cases c <;> decide +kernel
  rw [← NativeExecutableBudget.wordRat_cast,h]
  norm_cast

def prefixWords (inputs directions : Words) : List U64 :=
  inputs.val ++ directions.val ++ List.ofFn constantWord

def prefixBound (k : Nat) (inputs directions expected : Words) : Prop :=
  inputs.length = k ∧ directions.length = k ∧ expected.val = prefixWords inputs directions

instance (k : Nat) (inputs directions expected : Words) : Decidable (prefixBound k inputs directions expected) := by
  unfold prefixBound
  infer_instance

theorem prefix_length (k : Nat) (inputs directions expected : Words) (h : prefixBound k inputs directions expected) :
    expected.length = k+k+3 := by
  obtain ⟨hi,hd,he⟩ := h
  change inputs.val.length = k at hi
  change directions.val.length = k at hd
  change expected.val.length = _
  rw [he]
  simp [prefixWords,hi,hd,Nat.add_assoc]

noncomputable def prefixEnv (expected : Words) (k : Nat) : Env k := fun i => wordReal expected.val[i.val]!.val

theorem prefix_meaning (k : Nat) (inputs directions expected : Words) (rows : Rows)
    (h : prefixBound k inputs directions expected) :
    prefixMeaning (prefixEnv expected (k+k)) (programExact expected rows) := by
  have hlen := prefix_length k inputs directions expected h
  obtain ⟨hi,hd,he⟩ := h
  refine ⟨?_,?_⟩
  · intro i
    rw [programExact,ite_eq_left (by omega : i.val < expected.length)]
    rfl
  · intro c
    rw [programExact,ite_eq_left (by omega : k+k+c.val < expected.length)]
    change inputs.val.length = k at hi
    change directions.val.length = k at hd
    have hl : (inputs.val++directions.val).length = k+k := by simp [hi,hd]
    rw [he,prefixWords,getElem!_pos _ _ (by simp; omega),List.getElem_append_right (by omega)]
    simp only [hl,Nat.add_sub_cancel_left,List.getElem_ofFn]
    exact constant_word_real c

theorem prefix_inputs (k : Nat) (inputs directions expected : Words)
    (h : prefixBound k inputs directions expected) :
    interpret (prefixEnv expected (k+k)) (inputExpr k) = prefixEnv inputs k ∧
      interpret (prefixEnv expected (k+k)) (directionExpr k) = prefixEnv directions k := by
  obtain ⟨hi,hd,he⟩ := h
  change inputs.val.length = k at hi
  change directions.val.length = k at hd
  have hl : (inputs.val++directions.val).length = k+k := by simp [hi,hd]
  constructor <;> funext i
  · simp only [interpret,inputExpr,denote,prefixEnv]
    rw [he,prefixWords,getElem!_pos _ _ (by simp; omega),
      List.getElem_append_left (by omega),List.getElem_append_left (by omega),getElem!_pos _ _ (by omega)]
  · simp only [interpret,directionExpr,denote,prefixEnv]
    rw [he,prefixWords,getElem!_pos _ _ (by simp; omega),
      List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
    simp [hi,getElem!_pos directions.val i.val (by omega)]

/-- The expected input words, row list and ordered outputs are bound to a
normalized graph and its separately supplied input and direction words. -/
def graphBound (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) : Prop :=
  prefixBound k inputs directions expected ∧ codeRows rows = (compile t output).1 ∧
    outputRegs indices = (compile t output).2

instance (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) : Decidable (graphBound t output inputs directions expected rows indices) := by
  unfold graphBound
  infer_instance

theorem graph_program_exact (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (h : graphBound t output inputs directions expected rows indices) :
    (outputRegs indices).map (programExact expected rows) =
      targets t output (prefixEnv inputs k) (prefixEnv directions k) := by
  obtain ⟨hp,hr,hi⟩ := h
  have hlen := prefix_length k inputs directions expected hp
  have hl := (lowerMany_layout (outputs t output) (k+k+3) (by omega)).1
  have hl' : allRows rowLayout expected.length (codeRows rows) := by rw [hlen,hr]; exact hl
  have hm := program_meaning expected rows hl'
  rw [hlen,hr] at hm
  have hx := prefix_meaning k inputs directions expected rows hp
  have hc := compile_sound t output (prefixEnv expected (k+k)) (programExact expected rows) hx hm
  obtain ⟨hxi,hxd⟩ := prefix_inputs k inputs directions expected hp
  rw [hxi,hxd,← hi] at hc
  exact hc

def certifyGraphBudget (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (words actual : Words) : Result (Option (Array ℚ)) :=
  if graphBound t output inputs directions expected rows indices then
    certifyBoundBudget expected rows indices words actual
  else ok none

/-- On acceptance, every exported word is bounded relative to the value,
directional derivative, gradient or HVP of the exact normalized scalar
AD tape. The hypotheses of the classical derivative interpretation are
provided by NativeScalarGraphReal (not a public V4 graph mapping). -/
theorem certifyGraphBudget_spec (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (words actual : Words) :
    certifyGraphBudget t output inputs directions expected rows indices words actual ⦃ r => ∀ rs, r = some rs →
      (∀ j < indices.length, |wordReal actual.val[j]!.val -
        (targets t output (prefixEnv inputs k) (prefixEnv directions k))[j]!| ≤ (rs[indices.val[j]!.val]! : ℝ)) ⦄ := by
  unfold certifyGraphBudget
  split
  next h =>
    have he := graph_program_exact t output inputs directions expected rows indices h
    apply WP.spec_mono (certifyBoundBudget_program_spec expected rows indices words actual)
    intro r hr rs ht j hj
    have hh := (hr rs ht).1 j hj
    have hj' : j < indices.val.length := hj
    have hj'' : j < ((outputRegs indices).map (programExact expected rows)).length := by simp [outputRegs,hj']
    have hget := congrArg (fun l : List ℝ => l[j]!) he
    change ((outputRegs indices).map (programExact expected rows))[j]! = _ at hget
    rw [getElem!_pos ((outputRegs indices).map (programExact expected rows)) j hj''] at hget
    simp only [outputRegs,List.map_map,List.getElem_map,Function.comp_apply] at hget
    rw [getElem!_pos indices.val j hj'] at hh
    rw [hget] at hh
    simpa [getElem!_pos indices.val j hj'] using hh
  next _ => simp

end AxiomADResearch.NativeScalarGraphCompiler
