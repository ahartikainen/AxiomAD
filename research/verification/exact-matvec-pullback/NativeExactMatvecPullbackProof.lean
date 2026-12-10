import ExactMatvecPullback
import NativeExactMatvecProof
import NativeExactMatvecPullbackCalculus

namespace AxiomADResearch.NativeExactMatvecPullbackProof
open Aeneas Aeneas.Std Result ControlFlow native_guards exact_matvec exact_matvec_pullback
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactArithmeticCalculus NativeExactDotProof
open NativeExactMatvecProof
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

abbrev Seeds := Slice U64
abbrev columnShape (len rows cols col : Nat) : Prop := col < cols ∧ rows * cols = len
abbrev matrixShape (len rows cols row col : Nat) : Prop := row < rows ∧ col < cols ∧ rows * cols = len

theorem extent_spec (len rows cols : Usize) :
    extent_valid len rows cols ⦃ b => (b = true ↔ rows.val*cols.val=len.val) ⦄ := by
  unfold extent_valid
  have hc := Usize.checked_mul_bv_spec rows cols
  have hl : len.val ≤ Usize.max := by scalar_tac
  cases he : Usize.checked_mul rows cols with
  | none =>
    rw [he] at hc
    have hn : rows.val * cols.val ≠ len.val := by omega
    simp [he,Aeneas.Std.lift,WP.spec_ok,hn]
  | some n =>
    rw [he] at hc
    simp only [he,Aeneas.Std.lift]
    apply WP.spec_bind (Pₘ := fun o => o = some n) ((WP.spec_ok (some n)).mpr rfl)
    intro o ho
    subst o
    apply (WP.spec_ok _).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      rw [← h]
      exact hc.2.1.symm
    · intro h
      exact UScalar.eq_of_val_eq (hc.2.1.trans h)

theorem column_index (len rows cols col row : Nat) (hs : columnShape len rows cols col)
    (hr : row < rows) : row*cols+col < len := by
  have hb := row_bounds len rows cols row ⟨hr,hs.2⟩
  omega

abbrev seedLane (a : ActiveWord) (v : U64) : exact_dot.DotLane := ⟨a.value,v,a.direction,0#u64⟩
abbrev columnLane (a : Words) (v : Seeds) (cols col r : Nat) : exact_dot.DotLane :=
  seedLane a.val[r*cols+col]! v.val[r]!
abbrev matrixLane (x : Words) (v : Seeds) (r c : Nat) : exact_dot.DotLane :=
  seedLane x.val[c]! v.val[r]!

noncomputable def columnPrefix (a : Words) (v : Seeds) (cols col : Nat) : Nat → Option Pair → Prop
  | 0 => Return (0#u64,0#u64)
  | k+1 => RBind (columnPrefix a v cols col k) (fun acc => stepPolicy (columnLane a v cols col k) acc)

theorem column_prefix_unique (a : Words) (v : Seeds) (cols col k : Nat) :
    Functional (columnPrefix a v cols col k) := by
  induction k with
  | zero => exact return_functional _
  | succ k ih => exact rbind_functional ih (fun acc => step_functional _ acc)

theorem column_prefix_failure (a : Words) (v : Seeds) (cols col k l : Nat) (h : k ≤ l)
    (hp : columnPrefix a v cols col k none) : columnPrefix a v cols col l none := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using hp
  | succ d ih =>
    change RBind (columnPrefix a v cols col (k+d)) (fun acc => stepPolicy (columnLane a v cols col (k+d)) acc) none
    exact ⟨none,ih (by omega),rfl⟩

theorem pullback_step_spec (a : ActiveWord) (v : U64) (acc : Pair) :
    pullback_step a v acc ⦃ r => stepPolicy (seedLane a v) acc r ⦄ := by
  exact step_policy (seedLane a v) acc

theorem column_loop_spec (a : Words) (v : Seeds) (cols col : Usize)
    (hs : columnShape a.length v.length cols.val col.val) :
    exact_matvec_pullback_x_loop a v cols col 0#usize (0#u64,0#u64) ⦃ r => columnPrefix a v cols.val col.val v.length r ⦄ := by
  unfold exact_matvec_pullback_x_loop
  apply loop.spec_decr_nat (fun p : Usize × Pair => v.length-p.1.val)
    (fun p => p.1.val ≤ v.length ∧ columnPrefix a v cols.val col.val p.1.val (some p.2))
    _ _ _ ?_ ?_
  · rintro ⟨i,acc⟩ hi
    dsimp only at hi ⊢
    unfold exact_matvec_pullback_x_loop.body
    dsimp only
    split
    next h =>
      have hv : i.val < v.length := h
      have ha := column_index a.length v.length cols.val col.val i.val hs hv
      have hm : i.val*cols.val ≤ Usize.max := by have := a.property; scalar_tac
      apply WP.spec_bind (Usize.mul_spec (x:=i) (y:=cols) hm)
      intro off hoff
      have hoff' : off.val=i.val*cols.val := hoff
      have hm' : off.val+col.val ≤ Usize.max := by have := a.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x:=off) (y:=col) hm')
      intro j hj
      have hj' : j.val=i.val*cols.val+col.val := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec a j (by omega))
      intro av hav
      apply WP.spec_bind (Slice.index_usize_spec v i hv)
      intro vv hvv
      have he : columnLane a v cols.val col.val i.val = seedLane av vv := by
        have ha' : i.val*cols.val+col.val < a.val.length := ha
        have hv' : i.val < v.val.length := hv
        unfold columnLane
        rw [getElem!_pos a.val _ ha',getElem!_pos v.val _ hv']
        have haeq : a.val[i.val*cols.val+col.val] = av := by simpa only [hj'] using hav.symm
        rw [haeq,← hvv]
      apply WP.spec_bind (pullback_step_spec av vv acc)
      intro r hr
      rw [← he] at hr
      cases r with
      | none =>
        apply (WP.spec_ok _).mpr
        exact column_prefix_failure a v cols.val col.val (i.val+1) v.length (by omega) ⟨some acc,hi.2,hr⟩
      | some z =>
        have hm'' : i.val+(1#usize).val ≤ Usize.max := by have := v.property; scalar_tac
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) hm'')
        intro j' hj''
        have he' : j'.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [he']
        exact ⟨some acc,hi.2,hr⟩
    next h =>
      have hn : v.length ≤ i.val := by scalar_tac
      have he : i.val=v.length := by omega
      apply (WP.spec_ok _).mpr
      simpa only [← he] using hi.2
  · exact ⟨by simp,rfl⟩

def columnPolicy (a : Words) (v : Seeds) (cols col : Usize) (r : Option Pair) : Prop :=
  if columnShape a.length v.length cols.val col.val then columnPrefix a v cols.val col.val v.length r
  else r = none

theorem column_functional (a : Words) (v : Seeds) (cols col : Usize) : Functional (columnPolicy a v cols col) := by
  unfold columnPolicy
  split
  · exact column_prefix_unique _ _ _ _ _
  · intro r s hr hs; exact hr.trans hs.symm

theorem column_policy (a : Words) (v : Seeds) (cols col : Usize) :
    exact_matvec_pullback_x a v cols col ⦃ r => columnPolicy a v cols col r ⦄ := by
  unfold exact_matvec_pullback_x
  split
  next h =>
    have hn : ¬ col.val < cols.val := by scalar_tac
    simp [WP.spec_ok,columnPolicy,columnShape,hn]
  next h =>
    have hc : col.val < cols.val := by scalar_tac
    apply WP.spec_bind (extent_spec (Slice.len a) (Slice.len v) cols)
    intro b hb
    cases b with
    | false =>
      have hn : v.length*cols.val ≠ a.length := by simpa using hb.symm
      simp [WP.spec_ok,columnPolicy,columnShape,hn]
    | true =>
      have he : v.length*cols.val = a.length := hb.mp rfl
      have hs : columnShape a.length v.length cols.val col.val := ⟨hc,he⟩
      apply WP.spec_mono (column_loop_spec a v cols col hs)
      intro r hr
      simpa only [columnPolicy,ite_eq_left hs] using hr

abbrev pairPolicy (l : exact_dot.DotLane) : Option Pair → Prop :=
  RBind (lanePolicy l) (fun p => Return (p.value,p.tangent))

def matrixPolicy (len : Usize) (x : Words) (v : Seeds) (row col : Usize) (r : Option Pair) : Prop :=
  if matrixShape len.val v.length x.length row.val col.val then pairPolicy (matrixLane x v row.val col.val) r
  else r=none

theorem matrix_functional (len : Usize) (x : Words) (v : Seeds) (row col : Usize) :
    Functional (matrixPolicy len x v row col) := by
  unfold matrixPolicy
  split
  · apply rbind_functional (mul_jet_functional _ _ _ _)
    intro p; exact return_functional _
  · intro r s hr hs; exact hr.trans hs.symm

theorem matrix_policy (len : Usize) (x : Words) (v : Seeds) (row col : Usize) :
    exact_matvec_pullback_a len x v row col ⦃ r => matrixPolicy len x v row col r ⦄ := by
  unfold exact_matvec_pullback_a
  dsimp only
  split
  next h =>
    have hn : ¬ row.val < v.length := by scalar_tac
    simp [WP.spec_ok,matrixPolicy,matrixShape,hn]
  next h =>
    have hr : row.val < v.length := by scalar_tac
    split
    next h' =>
      have hn : ¬ col.val < x.length := by scalar_tac
      simp [WP.spec_ok,matrixPolicy,matrixShape,hn]
    next h' =>
      have hc : col.val < x.length := by scalar_tac
      apply WP.spec_bind (extent_spec len (Slice.len v) (Slice.len x))
      intro b hb
      cases b with
      | false =>
        have hn : v.length*x.length ≠ len.val := by simpa using hb.symm
        simp [WP.spec_ok,matrixPolicy,matrixShape,hn]
      | true =>
        have he : v.length*x.length = len.val := hb.mp rfl
        have hs : matrixShape len.val v.length x.length row.val col.val := ⟨hr,hc,he⟩
        simp only [ite_true,matrixPolicy,ite_eq_left hs]
        apply WP.spec_bind (Slice.index_usize_spec x col hc)
        intro xv hxv
        apply WP.spec_bind (Slice.index_usize_spec v row hr)
        intro vv hvv
        have eq : matrixLane x v row.val col.val = seedLane xv vv := by
          unfold matrixLane
          rw [getElem!_pos x.val _ hc,getElem!_pos v.val _ hr,← hxv,← hvv]
        rw [eq]
        apply WP.spec_bind (mul_policy_spec xv.value vv xv.direction 0#u64)
        intro o ho
        cases o with
        | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
        | some p => exact (WP.spec_ok _).mpr ⟨some p,ho,rfl⟩

noncomputable def columnV (a : Words) (v : Seeds) (cols col k : Nat) : ℚ :=
  ∑ r : Fin k, laneValue (columnLane a v cols col r.val)
noncomputable def columnT (a : Words) (v : Seeds) (cols col k : Nat) : ℚ :=
  ∑ r : Fin k, laneTangent (columnLane a v cols col r.val)

theorem column_prefix_value (a : Words) (v : Seeds) (cols col k : Nat) (z : Pair)
    (hp : columnPrefix a v cols col k (some z)) :
    (∀ i < k, laneFinite (columnLane a v cols col i)) ∧
    wordDecode z.1 = some (columnV a v cols col k) ∧
    wordDecode z.2 = some (columnT a v cols col k) := by
  induction k generalizing z with
  | zero =>
    have he : z = (0#u64,0#u64) := Option.some.inj hp
    subst z
    simp [columnV,columnT,decode_zero]
  | succ k ih =>
    obtain ⟨o,ho,hr⟩ := hp
    cases o with
    | none => contradiction
    | some acc =>
      obtain ⟨hl,hv,ht⟩ := ih acc ho
      obtain ⟨⟨p,hp'⟩,hv',ht'⟩ := step_value (columnLane a v cols col k) acc z _ _ hv ht hr
      refine ⟨?_,?_,?_⟩
      · intro i hi
        by_cases he : i=k
        · subst i; exact (lane_value _ p hp').1
        · exact hl i (by omega)
      · simpa only [columnV,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last] using hv'
      · simpa only [columnT,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last] using ht'

theorem matrix_pair_value (l : exact_dot.DotLane) (z : Pair) (hp : pairPolicy l (some z)) :
    laneFinite l ∧ wordDecode z.1 = some (laneValue l) ∧ wordDecode z.2 = some (laneTangent l) := by
  obtain ⟨o,ho,hr⟩ := hp
  cases o with
  | none => contradiction
  | some p =>
    have he : z=(p.value,p.tangent) := Option.some.inj hr
    subst z
    obtain ⟨hf,hv,ht,_⟩ := lane_value l p ho
    exact ⟨hf,hv,ht⟩

noncomputable def realMatrix (a : Words) (rows cols : Nat) (field : ActiveWord → U64) : Fin rows → Fin cols → ℝ :=
  fun r c => (qword (field a.val[r.val*cols+c.val]!) : ℚ)
noncomputable def realSeed (v : Seeds) : Fin v.length → ℝ := fun r => (qword v.val[r.val]! : ℚ)

theorem column_value_real (a : Words) (v : Seeds) (cols : Nat) (c : Fin cols) :
    (columnV a v cols c.val v.length : ℝ) = NativeExactMatvecPullbackCalculus.gradX
      (realMatrix a v.length cols ActiveWord.value) (realSeed v) c := by
  simp [columnV,columnLane,seedLane,laneValue,realMatrix,realSeed,NativeExactMatvecPullbackCalculus.gradX,Rat.cast_sum]

theorem column_tangent_real (a : Words) (v : Seeds) (cols : Nat) (c : Fin cols) :
    (columnT a v cols c.val v.length : ℝ) = NativeExactMatvecPullbackCalculus.gradX
      (realMatrix a v.length cols ActiveWord.direction) (realSeed v) c := by
  simp [columnT,columnLane,seedLane,laneTangent,realMatrix,realSeed,NativeExactMatvecPullbackCalculus.gradX,Rat.cast_sum,qword,decode_zero]

theorem matrix_value_real (x : Words) (v : Seeds) (r : Fin v.length) (c : Fin x.length) :
    (laneValue (matrixLane x v r.val c.val) : ℝ) = NativeExactMatvecPullbackCalculus.gradA
      (vectorReal x ActiveWord.value) (realSeed v) r c := by
  simp [matrixLane,seedLane,laneValue,vectorReal,realSeed,NativeExactMatvecPullbackCalculus.gradA]

theorem matrix_tangent_real (x : Words) (v : Seeds) (r : Fin v.length) (c : Fin x.length) :
    (laneTangent (matrixLane x v r.val c.val) : ℝ) = NativeExactMatvecPullbackCalculus.gradA
      (vectorReal x ActiveWord.direction) (realSeed v) r c := by
  simp [matrixLane,seedLane,laneTangent,vectorReal,realSeed,NativeExactMatvecPullbackCalculus.gradA,qword,decode_zero]

def columnPost (a : Words) (v : Seeds) (cols col : Usize) (o : Option Pair) : Prop :=
  ∀ z, o=some z → ∃ h : columnShape a.length v.length cols.val col.val,
    (∀ i < v.length, laneFinite (columnLane a v cols.val col.val i)) ∧
    wordDecode z.1 = some (columnV a v cols.val col.val v.length) ∧
    wordDecode z.2 = some (columnT a v cols.val col.val v.length) ∧
    (columnV a v cols.val col.val v.length : ℝ) = NativeExactMatvecPullbackCalculus.gradX
      (realMatrix a v.length cols.val ActiveWord.value) (realSeed v) ⟨col.val,h.1⟩ ∧
    ∀ x : Fin cols.val → ℝ, HasDerivAt (fun t : ℝ => NativeExactMatvecPullbackCalculus.objective
      (realMatrix a v.length cols.val ActiveWord.value) (fun j => x j+t*(if j=⟨col.val,h.1⟩ then 1 else 0))
      (realSeed v)) (columnV a v cols.val col.val v.length : ℝ) 0

def matrixPost (len : Usize) (x : Words) (v : Seeds) (row col : Usize) (o : Option Pair) : Prop :=
  ∀ z, o=some z → ∃ h : matrixShape len.val v.length x.length row.val col.val,
    laneFinite (matrixLane x v row.val col.val) ∧
    wordDecode z.1 = some (laneValue (matrixLane x v row.val col.val)) ∧
    wordDecode z.2 = some (laneTangent (matrixLane x v row.val col.val)) ∧
    (laneValue (matrixLane x v row.val col.val) : ℝ) = NativeExactMatvecPullbackCalculus.gradA
      (vectorReal x ActiveWord.value) (realSeed v) ⟨row.val,h.1⟩ ⟨col.val,h.2.1⟩ ∧
    ∀ a : Fin v.length → Fin x.length → ℝ, HasDerivAt (fun t : ℝ => NativeExactMatvecPullbackCalculus.objective
      (fun i j => a i j+t*(if i=⟨row.val,h.1⟩ ∧ j=⟨col.val,h.2.1⟩ then 1 else 0))
      (vectorReal x ActiveWord.value) (realSeed v)) (laneValue (matrixLane x v row.val col.val) : ℝ) 0

theorem column_policy_value (a : Words) (v : Seeds) (cols col : Usize) (o : Option Pair)
    (hp : columnPolicy a v cols col o) : columnPost a v cols col o := by
  intro z hz
  subst o
  unfold columnPolicy at hp
  split at hp
  next hs =>
    obtain ⟨hf,hv,ht⟩ := column_prefix_value a v _ _ _ z hp
    refine ⟨hs,hf,hv,ht,column_value_real a v _ ⟨col.val,hs.1⟩,?_⟩
    intro x
    rw [column_value_real a v _ ⟨col.val,hs.1⟩]
    exact NativeExactMatvecPullbackCalculus.objective_partial_x _ x _ _
  next hs => contradiction

theorem matrix_policy_value (len : Usize) (x : Words) (v : Seeds) (row col : Usize) (o : Option Pair)
    (hp : matrixPolicy len x v row col o) : matrixPost len x v row col o := by
  intro z hz
  subst o
  unfold matrixPolicy at hp
  split at hp
  next hs =>
    obtain ⟨hf,hv,ht⟩ := matrix_pair_value _ z hp
    refine ⟨hs,hf,hv,ht,matrix_value_real x v ⟨row.val,hs.1⟩ ⟨col.val,hs.2.1⟩,?_⟩
    intro a
    rw [matrix_value_real x v ⟨row.val,hs.1⟩ ⟨col.val,hs.2.1⟩]
    exact NativeExactMatvecPullbackCalculus.objective_partial_a a _ _ _ _
  next hs => contradiction

/-- Actual shared-vector cotangent coordinate, complete local policy, no external premises. -/
theorem column_complete (a : Words) (v : Seeds) (cols col : Usize) :
    CompletePolicyRefinement (exact_matvec_pullback_x a v cols col) (columnPolicy a v cols col) (columnPost a v cols col) := by
  apply complete_policy_refinement _ (column_functional a v cols col)
  apply WP.spec_mono (column_policy a v cols col)
  intro r hr
  exact ⟨hr,column_policy_value a v cols col r hr⟩

/-- Actual matrix cotangent coordinate; independent of the unread matrix entries. -/
theorem matrix_complete (len : Usize) (x : Words) (v : Seeds) (row col : Usize) :
    CompletePolicyRefinement (exact_matvec_pullback_a len x v row col) (matrixPolicy len x v row col) (matrixPost len x v row col) := by
  apply complete_policy_refinement _ (matrix_functional len x v row col)
  apply WP.spec_mono (matrix_policy len x v row col)
  intro r hr
  exact ⟨hr,matrix_policy_value len x v row col r hr⟩

end AxiomADResearch.NativeExactMatvecPullbackProof
