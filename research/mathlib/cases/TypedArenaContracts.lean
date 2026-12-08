import Lean

namespace AxiomADResearch.TypedArenaContracts

/-- Allocation in units of scalar slots of one typed arena. Both memory and
    liveness intervals are half-open. A reverse pass must use an explicit
    execution schedule whose time coordinates include all backward uses. -/
structure Allocation where
  offset : Nat
  size : Nat
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def valid (capacity : Nat) (a : Allocation) : Prop :=
  a.first ≤ a.last ∧ a.offset + a.size ≤ capacity

instance (capacity : Nat) (a : Allocation) : Decidable (valid capacity a) :=
  inferInstanceAs (Decidable (_ ∧ _))

def live (a : Allocation) (time : Nat) : Prop :=
  a.first ≤ time ∧ time < a.last

def safePair (a b : Allocation) : Prop :=
  a.last ≤ b.first ∨ b.last ≤ a.first ∨
    a.offset + a.size ≤ b.offset ∨ b.offset + b.size ≤ a.offset

instance (a b : Allocation) : Decidable (safePair a b) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- A valid local index cannot exceed the arena capacity. -/
theorem index_in_bounds {capacity : Nat} {a : Allocation}
    (ha : valid capacity a) {i : Nat} (hi : i < a.size) :
    a.offset + i < capacity := by
  unfold valid at ha
  omega

/-- Two simultaneously live distinct allocations cannot alias an element
    when the pair has been admitted by the planner. -/
theorem live_no_alias {a b : Allocation} {time i j : Nat}
    (h : safePair a b) (ha : live a time) (hb : live b time)
    (hi : i < a.size) (hj : j < b.size) : a.offset + i ≠ b.offset + j := by
  unfold safePair at h
  unfold live at ha hb
  omega

theorem safePair_symm {a b : Allocation} (h : safePair a b) : safePair b a := by
  unfold safePair at *
  omega

/-- A validator of all unordered pairs, with no reliance on a proposed
    allocation algorithm being correct. -/
def checkPairs : List Allocation → Bool
  | [] => true
  | a :: as => as.all (fun b => decide (safePair a b)) && checkPairs as

theorem checkPairs_iff (as : List Allocation) :
    checkPairs as = true ↔ as.Pairwise safePair := by
  induction as with
  | nil => simp [checkPairs]
  | cons a as ih => simp [checkPairs, ih, List.pairwise_cons]

/-- Admission is complete for this sufficient non-overlap contract. -/
def checkLayout (capacity : Nat) (as : List Allocation) : Bool :=
  as.all (fun a => decide (valid capacity a)) && checkPairs as

theorem checkLayout_iff (capacity : Nat) (as : List Allocation) :
    checkLayout capacity as = true ↔
      (∀ a ∈ as, valid capacity a) ∧ as.Pairwise safePair := by
  simp [checkLayout, checkPairs_iff]

theorem admitted_index {capacity : Nat} {as : List Allocation}
    (h : checkLayout capacity as = true) {a : Allocation} (ha : a ∈ as)
    {i : Nat} (hi : i < a.size) : a.offset + i < capacity :=
  index_in_bounds ((checkLayout_iff capacity as).mp h |>.1 a ha) hi

/-- Pairwise admission applies to actual register positions even when some
    metadata records are equal. -/
theorem admitted_pair {capacity : Nat} {as : List Allocation}
    (h : checkLayout capacity as = true) (i j : Fin as.length) (hij : i.val < j.val) :
    safePair (as.get i) (as.get j) := by
  exact List.Pairwise.rel_getElem_of_lt i.isLt j.isLt ((checkLayout_iff capacity as).mp h).2 hij

theorem admitted_no_alias {capacity : Nat} {as : List Allocation}
    (h : checkLayout capacity as = true) (i j : Fin as.length) (hij : i.val < j.val)
    {time u v : Nat} (hi : live (as.get i) time) (hj : live (as.get j) time)
    (hu : u < (as.get i).size) (hv : v < (as.get j).size) :
    (as.get i).offset + u ≠ (as.get j).offset + v :=
  live_no_alias (admitted_pair h i j hij) hi hj hu hv

/-- Simple safe baseline allocation with no lifetime reuse. Inputs are
    (size, first-use, exclusive last-use). -/
def pack (base : Nat) : List (Nat × Nat × Nat) → List Allocation
  | [] => []
  | (n, f, l) :: rest => ⟨base, n, f, l⟩ :: pack (base+n) rest

def slots : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (n, _, _) :: rest => n + slots rest

theorem pack_length (base : Nat) (xs : List (Nat × Nat × Nat)) :
    (pack base xs).length = xs.length := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨n,f,l⟩; simp [pack, ih]

theorem pack_bounds (base : Nat) (xs : List (Nat × Nat × Nat))
    (a : Allocation) (h : a ∈ pack base xs) :
    base ≤ a.offset ∧ a.offset + a.size ≤ base + slots xs := by
  induction xs generalizing base with
  | nil => simp [pack] at h
  | cons x xs ih =>
    rcases x with ⟨n,f,l⟩
    simp only [pack, List.mem_cons] at h
    rcases h with rfl | h
    · simp [slots]
    · have h' := ih (base+n) h
      simp only [slots]
      omega

theorem pack_pairs (base : Nat) (xs : List (Nat × Nat × Nat)) :
    (pack base xs).Pairwise safePair := by
  induction xs generalizing base with
  | nil => simp [pack]
  | cons x xs ih =>
    rcases x with ⟨n,f,l⟩
    simp only [pack, List.pairwise_cons]
    refine ⟨?_, ih (base+n)⟩
    intro b hb
    exact Or.inr (Or.inr (Or.inl (pack_bounds (base+n) xs b hb).1))

theorem pack_valid (base : Nat) (xs : List (Nat × Nat × Nat))
    (h : ∀ x ∈ xs, x.2.1 ≤ x.2.2) :
    checkLayout (base + slots xs) (pack base xs) = true := by
  apply (checkLayout_iff _ _).mpr
  refine ⟨?_, pack_pairs base xs⟩
  intro a ha
  refine ⟨?_, (pack_bounds base xs a ha).2⟩
  induction xs generalizing base with
  | nil => simp [pack] at ha
  | cons x xs ih =>
    rcases x with ⟨n,f,l⟩
    simp only [pack, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h (n,f,l) (List.mem_cons_self ..)
    · exact ih (base+n) (fun x hx => h x (List.mem_cons_of_mem _ hx)) ha

/-- Differentiation activity belongs to the domain, not the byte width.
    Integer indices, categories and masks never get continuous adjoints. -/
inductive Domain where | real | integer | natural | categorical | boolean
  deriving DecidableEq, Repr

def adjointSlots (domain : Domain) (active : Bool) (n : Nat) : Nat :=
  if domain = .real ∧ active = true then n else 0

theorem inactive_no_adjoint (d : Domain) (n : Nat) : adjointSlots d false n = 0 := by
  simp [adjointSlots]

theorem discrete_no_adjoint (d : Domain) (h : d ≠ .real) (a : Bool) (n : Nat) :
    adjointSlots d a n = 0 := by simp [adjointSlots, h]

theorem active_real_adjoint (n : Nat) : adjointSlots .real true n = n := by
  simp [adjointSlots]

-- Lifetime reuse is permitted, overlapping live storage is rejected.
example : checkLayout 4 [⟨0,4,0,2⟩,⟨0,4,2,5⟩] = true := by decide
example : checkLayout 4 [⟨0,4,0,3⟩,⟨0,4,2,5⟩] = false := by decide
example : checkLayout 4 [⟨0,5,0,2⟩] = false := by decide
example : checkLayout 4 [⟨0,4,2,1⟩] = false := by decide

end AxiomADResearch.TypedArenaContracts
