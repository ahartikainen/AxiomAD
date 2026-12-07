module
public import StructuredGraphReference

@[expose] public section

namespace AxiomADResearch.NativeTapeReference
open NativeGraphJets NativeUnaryAdmission NativeUnaryReference RationalQuadrature
set_option maxHeartbeats 1500000

/-- Substitute already defined SSA slots into an expression. No evaluation
    or derivative information from the native engine is trusted. -/
def subst (f : Fin k → Expr n) : Expr k → Expr n
  | .var i => f i
  | .const c => .const c
  | .unary o a => .unary o (subst f a)
  | .add a b => .add (subst f a) (subst f b)
  | .mul a b => .mul (subst f a) (subst f b)

theorem subst_value (f : Fin k → Expr n) (x : Fin n → ℝ) (e : Expr k) :
    value x (subst f e) = value (fun i => value x (f i)) e := by
  induction e <;> simp_all [subst,value]

theorem subst_tangent (f : Fin k → Expr n) (x dx : Fin n → ℝ) (e : Expr k) :
    tangent x dx (subst f e) = tangent (fun i => value x (f i)) (fun i => tangent x dx (f i)) e := by
  induction e <;> simp_all [subst,tangent,subst_value]

theorem subst_mixed (f : Fin k → Expr n) (x dx u du : Fin n → ℝ) (e : Expr k) :
    mixed x dx u du (subst f e) = mixed (fun i => value x (f i))
      (fun i => tangent x dx (f i)) (fun i => tangent x u (f i))
      (fun i => mixed x dx u du (f i)) e := by
  induction e <;> simp_all [subst,mixed,subst_value,subst_tangent]

theorem subst_valid (f : Fin k → Expr n) (x : Fin n → ℝ) (e : Expr k)
    (hf : ∀ i, Valid x (f i)) (he : Valid (fun i => value x (f i)) e) : Valid x (subst f e) := by
  induction e with
  | var i => exact hf i
  | const _ => trivial
  | unary o a ih => exact ⟨ih he.1,by simpa only [subst_value] using he.2⟩
  | add a b ia ib => exact ⟨ia he.1,ib he.2⟩
  | mul a b ia ib => exact ⟨ia he.1,ib he.2⟩

theorem subst_jet (f : Fin k → Expr n) (x dx u du : Fin n → ℝ) (e : Expr k) :
    exactJet x dx u du (subst f e) = exactJet (fun i => value x (f i))
      (fun i => tangent x dx (f i)) (fun i => tangent x u (f i))
      (fun i => mixed x dx u du (f i)) e := by
  simp only [exactJet,subst_value,subst_tangent,subst_mixed]

/-- A typed single-assignment tape: each step may read only earlier slots.
    Repeated uses of the same slot preserve multiplicity. `Expr k` is a local
    instruction expression; scalar operations need only constant-sized ones. -/
inductive Tape (n : Nat) : Nat → Type where
  | inputs : Tape n n
  | step {k : Nat} : Tape n k → Expr k → Tape n (k+1)

/-- Denotational expansion is used in the theorem, not by the checker. -/
def expand : Tape n k → Fin k → Expr n
  | .inputs => .var
  | .step t e => Fin.lastCases (subst (expand t) e) (expand t)

/-- One interval evaluation per SSA instruction. The input and intermediate
    enclosures are retained so every output or intermediate can be checked. -/
def run (b : Fin n → Result4 Interval) (p : Nat) : Tape n k → Option (Fin k → Result4 Interval)
  | .inputs => some b
  | .step t e => do
    let old ← run b p t
    let z ← eval old p e
    pure (Fin.lastCases z old)

theorem run_sound (t : Tape n k) (b : Fin n → Result4 Interval) (x dx u du : Fin n → ℝ)
    (p : Nat) (out : Fin k → Result4 Interval)
    (hb : ∀ i, Contains4 (b i) ⟨x i,dx i,u i,du i⟩) (h : run b p t = some out) :
    ∀ i, Valid x (expand t i) ∧ Contains4 (out i) (exactJet x dx u du (expand t i)) := by
  induction t with
  | inputs =>
    simp only [run,Option.some.injEq] at h
    subst out
    intro i
    exact ⟨trivial,hb i⟩
  | @step k t e ih =>
    simp only [run] at h
    obtain ⟨old,hold,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ht := ih old hold
    obtain ⟨hv,he⟩ := eval_sound e old (fun i => value x (expand t i))
      (fun i => tangent x dx (expand t i)) (fun i => tangent x u (expand t i))
      (fun i => mixed x dx u du (expand t i)) p z (fun i => (ht i).2) hz
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [expand,Fin.lastCases_last]
      exact ⟨subst_valid _ _ _ (fun j => (ht j).1) hv,by rwa [subst_jet]⟩
    · simpa only [expand,Fin.lastCases_castSucc] using ht j

/-- Finite-word trace checker. Claims are indexed by their actual SSA slot,
    and any invalid index or nonfinite word is rejected. This interface is
    separate from the production V3 wire parser. -/
structure Claim where
  slot : Nat
  result : Result4 Nat

def admitSlot (out : Fin k → Result4 Interval) (atol rtol : ℚ) (c : Claim) : Bool :=
  if h : c.slot < k then
    match decodeResult c.result with
    | some r => within4 (out ⟨c.slot,h⟩) r atol rtol
    | none => false
  else false

theorem admit_slot_sound (out : Fin k → Result4 Interval) (atol rtol : ℚ) (c : Claim)
    (actual : Fin k → Result4 ℝ) (ha : ∀ i, Contains4 (out i) (actual i))
    (h : admitSlot out atol rtol c = true) :
    ∃ (hi : c.slot < k) (r : Result4 ℚ), decodeResult c.result = some r ∧ Error4 r (actual ⟨c.slot,hi⟩) atol rtol := by
  unfold admitSlot at h
  split at h
  next hi =>
    split at h
    next r hr => exact ⟨hi,r,hr,within4_sound _ _ _ _ _ (ha _) h⟩
    next _ => contradiction
  next _ => contradiction

/-- Validate every claimed intermediate or output, including duplicate slot
    claims. There is no claim of completeness if the caller omits slots. -/
def admitTrace (t : Tape n k) (x dx u du : Fin n → ℚ) (p : Nat) (atol rtol : ℚ)
    (claims : List Claim) : Bool :=
  match run (boxes x dx u du) p t with
  | some out => claims.all (admitSlot out atol rtol)
  | none => false

theorem admit_trace_sound (t : Tape n k) (x dx u du : Fin n → ℚ) (p : Nat) (atol rtol : ℚ)
    (claims : List Claim) (h : admitTrace t x dx u du p atol rtol claims = true) :
    (∀ i, Valid (fun j => (x j:ℝ)) (expand t i)) ∧
    ∀ c ∈ claims, ∃ (hi : c.slot < k) (r : Result4 ℚ), decodeResult c.result = some r ∧
      Error4 r (exactJet (fun i => (x i:ℝ)) (fun i => (dx i:ℝ)) (fun i => (u i:ℝ))
        (fun i => (du i:ℝ)) (expand t ⟨c.slot,hi⟩)) atol rtol := by
  unfold admitTrace at h
  split at h
  next out ho =>
    have hs := run_sound t _ (fun i => (x i:ℝ)) (fun i => (dx i:ℝ)) (fun i => (u i:ℝ))
      (fun i => (du i:ℝ)) p out (fun _ => ⟨point_sound _,point_sound _,point_sound _,point_sound _⟩) ho
    refine ⟨fun i => (hs i).1,?_⟩
    intro c hc
    exact admit_slot_sound out atol rtol c _ (fun i => (hs i).2) (List.all_eq_true.mp h c hc)
  next _ => contradiction

/-- Raw scalarized instructions. Index validation precedes interval evaluation.
    This is deliberately not the production V3 serialization format. -/
inductive WireOp where
  | constant (word : Nat)
  | copy (a : Nat)
  | unary (o : Op) (a : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  | sum (xs : List Nat)
  | dot (xs : List (Nat × Nat))
  | solveRow (diag rhs : Nat) (terms : List (Nat × Nat))

def readSlot (k i : Nat) : Option (Expr k) :=
  if h : i < k then some (.var ⟨i,h⟩) else none

theorem read_slot_valid (k i : Nat) (e : Expr k) (h : readSlot k i = some e) :
    ∃ hi : i < k, e = .var ⟨i,hi⟩ := by
  unfold readSlot at h
  split at h
  next hi => exact ⟨hi,(Option.some.inj h).symm⟩
  next _ => contradiction

def readTerm (k : Nat) (ab : Nat × Nat) : Option (Expr k) := do
  pure (.mul (← readSlot k ab.1) (← readSlot k ab.2))

def readOp (k : Nat) : WireOp → Option (Expr k)
  | .constant word => (decodeWord word).map Expr.const
  | .copy a => readSlot k a
  | .unary o a => (readSlot k a).map (Expr.unary o)
  | .add a b => do pure (.add (← readSlot k a) (← readSlot k b))
  | .mul a b => readTerm k (a,b)
  | .sum xs => (xs.mapM (readSlot k)).map StructuredGraphReference.sumExpr
  | .dot xs => (xs.mapM (readTerm k)).map StructuredGraphReference.sumExpr
  | .solveRow d b xs => do
    pure (StructuredGraphReference.solveRow (← readSlot k d) (← readSlot k b) (← xs.mapM (readTerm k)))

def decodeFrom (t : Tape n k) : (ops : List WireOp) → Option (Tape n (k+ops.length))
  | [] => some t
  | op::ops => do
    let e ← readOp k op
    let out ← decodeFrom (.step t e) ops
    pure (cast (congrArg (Tape n) (by simp [Nat.add_comm,Nat.add_left_comm])) out)

def decodeTape (n : Nat) (ops : List WireOp) : Option (Tape n (n+ops.length)) :=
  decodeFrom (.inputs : Tape n n) ops

/-- Require exactly one claim per slot in ascending order, including inputs.
    This prevents an empty or selective trace being admitted as complete. -/
def admitCompleteTrace (t : Tape n k) (x dx u du : Fin n → ℚ) (p : Nat) (atol rtol : ℚ)
    (claims : List Claim) : Bool :=
  (claims.map Claim.slot == List.range k) && admitTrace t x dx u du p atol rtol claims

theorem complete_trace_sound (t : Tape n k) (x dx u du : Fin n → ℚ) (p : Nat) (atol rtol : ℚ)
    (claims : List Claim) (h : admitCompleteTrace t x dx u du p atol rtol claims = true) :
    (∀ i, Valid (fun j => (x j:ℝ)) (expand t i)) ∧ claims.map Claim.slot = List.range k ∧
    ∀ i : Fin k, ∃ c ∈ claims, c.slot = i.val ∧ ∃ r : Result4 ℚ, decodeResult c.result = some r ∧
      Error4 r (exactJet (fun j => (x j:ℝ)) (fun j => (dx j:ℝ)) (fun j => (u j:ℝ))
        (fun j => (du j:ℝ)) (expand t i)) atol rtol := by
  have hh := h
  simp only [admitCompleteTrace,Bool.and_eq_true] at hh
  obtain ⟨hl,ha⟩ := hh
  have hl' : claims.map Claim.slot = List.range k := eq_of_beq hl
  obtain ⟨hv,hs⟩ := admit_trace_sound t x dx u du p atol rtol claims ha
  refine ⟨hv,hl',?_⟩
  intro i
  have hm : i.val ∈ claims.map Claim.slot := by rw [hl']; exact List.mem_range.mpr i.isLt
  obtain ⟨c,hc,hi⟩ := List.mem_map.mp hm
  obtain ⟨hi',r,hr,he⟩ := hs c hc
  refine ⟨c,hc,hi,r,hr,?_⟩
  have heq : (⟨c.slot,hi'⟩ : Fin k) = i := Fin.ext hi
  rwa [heq] at he

end AxiomADResearch.NativeTapeReference
