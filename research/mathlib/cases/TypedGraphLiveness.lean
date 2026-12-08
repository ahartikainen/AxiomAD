import TypedGraphAdmission
import TypedArenaContracts

namespace AxiomADResearch.TypedGraphLiveness
open TypedScalarGraph TypedGraphAdmission TypedArenaContracts

/-- Use oldest-first absolute register IDs for the lifetime planner. -/
def absolute (r : Ref Γ t) : Nat := Γ.length - 1 - index r

theorem absolute_bound (r : Ref Γ t) : absolute r < Γ.length := by
  have h := index_bound r
  unfold absolute
  omega

/-- All syntactic operand references, including both branches of a select.
    Repeated references are preserved. This conservatively includes uses in
    a branch that is not selected at runtime. -/
def uses : Expr Γ t → List Nat
  | .reg r => [absolute r]
  | .lit _ => []
  | .add a b | .mul a b | .iadd a b | .catEq a b => uses a ++ uses b
  | .neg a | .intReal a | .not a => uses a
  | .select c a b => uses c ++ uses a ++ uses b

theorem uses_bound (e : Expr Γ t) (r : Nat) (h : r ∈ uses e) : r < Γ.length := by
  induction e with
  | reg x =>
    simp [uses] at h
    subst r
    exact absolute_bound x
  | lit _ => simp [uses] at h
  | add a b ia ib | mul a b ia ib | iadd a b ia ib | catEq a b ia ib =>
    simp only [uses,List.mem_append] at h
    exact h.elim ia ib
  | neg a ia | intReal a ia | not a ia => exact ia h
  | select c a b ic ia ib =>
    simp only [uses,List.mem_append] at h
    exact h.elim (fun h => h.elim ic ia) ib

structure Step where
  output : Nat
  operands : List Nat
  deriving Repr

def forward : Tape Γ Δ → List Step
  | .done => []
  | .step e rest => ⟨Γ.length,uses e⟩ :: forward rest

theorem forward_length (t : Tape Γ Δ) : Γ.length + (forward t).length = Δ.length := by
  induction t with
  | done => simp [forward]
  | step e rest ih => simp [forward] at *; omega

/-- Every emitted instruction reads previously defined registers only. -/
theorem forward_operands (t : Tape Γ Δ) (s : Step) (h : s ∈ forward t)
    (r : Nat) (hr : r ∈ s.operands) : r < s.output := by
  induction t with
  | done => simp [forward] at h
  | step e rest ih =>
    simp only [forward,List.mem_cons] at h
    rcases h with rfl | h
    · exact uses_bound e r hr
    · exact ih h

theorem forward_output_bound (t : Tape Γ Δ) (s : Step) (h : s ∈ forward t) : s.output < Δ.length := by
  induction t with
  | done => simp [forward] at h
  | step e rest ih =>
    simp only [forward,List.mem_cons] at h
    rcases h with rfl | h
    · have h := forward_length rest
      simp only [List.length_cons] at h
      dsimp only
      omega
    · exact ih h

/-- Each reference event lists every primal slot conservatively retained
    during that event. Include initial input writes, all forward and reverse
    accesses, and a seed event for requested outputs. No checkpoint replay
    or native allocator is asserted by this schedule. -/
def accesses (t : Tape Γ Δ) (outputs : List Nat) : List (List Nat) :=
  let steps := (forward t).map (fun s => s.output :: s.operands)
  [(List.range Γ.length)] ++ steps ++ [outputs] ++ steps.reverse

/-- First occurrence, or one past the event list if unused. -/
def firstAccess (r : Nat) (time : Nat) : List (List Nat) → Nat
  | [] => time
  | xs :: rest => if r ∈ xs then time else firstAccess r (time+1) rest

/-- Exclusive last occurrence, or zero if unused. -/
def lastAccess (r : Nat) (time : Nat) : List (List Nat) → Nat
  | [] => 0
  | xs :: rest => max (if r ∈ xs then time+1 else 0) (lastAccess r (time+1) rest)

theorem first_access_le (r time i : Nat) (events : List (List Nat)) (xs : List Nat)
    (h : events[i]? = some xs) (hr : r ∈ xs) : firstAccess r time events ≤ time+i := by
  induction events generalizing time i with
  | nil => simp at h
  | cons a rest ih =>
    by_cases ha : r ∈ a
    · simp [firstAccess,ha]
    · cases i with
      | zero =>
        simp at h
        subst xs
        contradiction
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        simp [firstAccess,ha]
        have h := ih (time+1) i h
        omega

theorem last_access_gt (r time i : Nat) (events : List (List Nat)) (xs : List Nat)
    (h : events[i]? = some xs) (hr : r ∈ xs) : time+i < lastAccess r time events := by
  induction events generalizing time i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero =>
      simp at h
      subst xs
      simp [lastAccess,hr]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have hh := ih (time+1) i h
      have hm := le_max_right (if r ∈ a then time+1 else 0) (lastAccess r (time+1) rest)
      simp only [lastAccess]
      omega

/-- Extract a half-open lifetime from actual reference events, with an
    empty valid interval for unused slots. Offset assignment is independent. -/
def allocation (r offset : Nat) (events : List (List Nat)) : Allocation :=
  let first := firstAccess r 0 events
  ⟨offset,1,first,max first (lastAccess r 0 events)⟩

theorem allocation_valid (r offset capacity : Nat) (events : List (List Nat))
    (h : offset+1 ≤ capacity) : valid capacity (allocation r offset events) := by
  exact ⟨le_max_left _ _,h⟩

theorem allocation_live (r offset i : Nat) (events : List (List Nat)) (xs : List Nat)
    (h : events[i]? = some xs) (hr : r ∈ xs) : live (allocation r offset events) i := by
  have hf := first_access_le r 0 i events xs h hr
  have hl := last_access_gt r 0 i events xs h hr
  unfold live allocation
  dsimp only
  omega

/-- Two slots accessed by the same event cannot share a physical cell in
    an admitted layout. The time intervals are derived, not supplied by an
    unverified caller. -/
theorem accessed_no_alias (r s offR offS i : Nat) (events : List (List Nat)) (xs : List Nat)
    (h : events[i]? = some xs) (hr : r ∈ xs) (hs : s ∈ xs)
    (safe : safePair (allocation r offR events) (allocation s offS events)) : offR ≠ offS := by
  have hn := live_no_alias safe (allocation_live r offR i events xs h hr)
    (allocation_live s offS i events xs h hs) (i:=0) (j:=0) (by change 0 < 1; decide) (by change 0 < 1; decide)
  simpa [allocation] using hn

example : allocation 1 4 [[0,1],[2,1],[2],[0,2]] = ⟨4,1,0,2⟩ := by decide
example : allocation 2 4 [[0,1],[2,1],[2],[0,2]] = ⟨4,1,1,4⟩ := by decide
example : allocation 3 4 [[0,1],[2,1],[2],[0,2]] = ⟨4,1,4,4⟩ := by decide
example : checkLayout 1 [allocation 1 0 [[1],[1],[2]],allocation 2 0 [[1],[1],[2]]] = true := by decide
example : checkLayout 1 [allocation 1 0 [[1],[1,2],[2]],allocation 2 0 [[1],[1,2],[2]]] = false := by decide

end AxiomADResearch.TypedGraphLiveness
