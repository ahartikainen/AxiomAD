import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

namespace AxiomADResearch.FiniteSearch

/-- The score is a planner-supplied natural number, not a measured runtime. -/
structure Candidate (α : Type) where
  plan : α
  score : Nat
  deriving Repr

/-- Validate each candidate, then choose the lowest score among valid
candidates. Tie-breaking uses first occurrence. -/
def best {α : Type} (ok : α → Bool) : List (Candidate α) → Option (Candidate α)
  | [] => none
  | c :: cs =>
    let rest := best ok cs
    if ok c.plan then
      match rest with
      | none => some c
      | some r => if c.score ≤ r.score then some c else some r
    else rest

theorem best_valid {α : Type} (ok : α → Bool) (cs : List (Candidate α)) (c : Candidate α)
    (h : best ok cs = some c) : c ∈ cs ∧ ok c.plan = true := by
  induction cs with
  | nil => simp [best] at h
  | cons a cs ih =>
    simp only [best] at h
    split at h
    next ha =>
      split at h
      next => cases h; exact ⟨by simp,ha⟩
      next r hr =>
        split at h
        · cases h; exact ⟨by simp,ha⟩
        · cases h; have p := ih hr; exact ⟨List.mem_cons_of_mem _ p.1,p.2⟩
    next =>
      have p := ih h
      exact ⟨List.mem_cons_of_mem _ p.1,p.2⟩

theorem best_none {α : Type} (ok : α → Bool) (cs : List (Candidate α)) :
    best ok cs = none ↔ ∀ c ∈ cs, ok c.plan = false := by
  induction cs with
  | nil => simp [best]
  | cons a cs ih =>
    simp only [best]
    split
    next ha =>
      constructor
      · intro h; split at h
        · contradiction
        · split at h <;> contradiction
      · intro h; have hf := h a (by simp); simp [ha] at hf
    next ha =>
      rw [ih]
      constructor
      · intro h c hc
        rcases List.mem_cons.mp hc with he | hm
        · subst c; simpa using ha
        · exact h c hm
      · intro h c hc; exact h c (List.mem_cons_of_mem _ hc)

/-- Optimal within the enumerated, accepted candidates (not a global search
across every possible computational graph). -/
theorem best_min {α : Type} (ok : α → Bool) (cs : List (Candidate α)) (c : Candidate α)
    (h : best ok cs = some c) (d : Candidate α) (hd : d ∈ cs) (hv : ok d.plan = true) :
    c.score ≤ d.score := by
  induction cs generalizing c with
  | nil => simp at hd
  | cons a cs ih =>
    simp only [best] at h
    rcases List.mem_cons.mp hd with he | hm
    · subst d
      rw [hv] at h
      simp only [ite_true] at h
      split at h
      · cases h; exact Nat.le_refl _
      · split at h
        · cases h; exact Nat.le_refl _
        · rename_i r hr hn; cases h; omega
    · split at h
      next ha =>
        split at h
        next hr =>
          exact False.elim (by have hf := (best_none ok cs).mp hr d hm; simp [hv] at hf)
        next r hr =>
          have hrd := ih r hr hm
          split at h
          · rename_i hle; cases h; exact Nat.le_trans hle hrd
          · cases h; exact hrd
      next => exact ih c h hm

variable {K : Type} [Field K] [DecidableEq K] {m n : Nat}

def sameMatrix (A B : Matrix (Fin m) (Fin n) K) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

omit [Field K] in
theorem sameMatrix_iff (A B : Matrix (Fin m) (Fin n) K) : sameMatrix A B = true ↔ A = B := by
  simp only [sameMatrix, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]
  constructor
  · intro h; ext i j; exact h i j
  · intro h; subst B; exact fun _ _ => rfl

/-- A plan evaluator may be arbitrarily structured; selection is independent
of how a proposed decomposition was discovered. Only exact fixed matrix
semantics are checked, not numerical accuracy or active-parameter equality. -/
theorem certified_selection {α : Type} (denote : α → Matrix (Fin m) (Fin n) K)
    (A : Matrix (Fin m) (Fin n) K) (cs : List (Candidate α)) (c : Candidate α)
    (h : best (fun p => sameMatrix A (denote p)) cs = some c) (x : Fin n → K) :
    (denote c.plan).mulVec x = A.mulVec x := by
  have he := (sameMatrix_iff A (denote c.plan)).mp (best_valid _ _ _ h).2
  rw [← he]

#eval do
  let cs : List (Candidate Nat) := [⟨1,20⟩,⟨2,1⟩,⟨3,5⟩,⟨5,5⟩]
  unless (best (fun i => i % 2 == 1) cs).map Candidate.plan == some 3 do
    throw (IO.userError "valid minimum and tie policy")
  unless (best (fun _ => false) cs).isNone do throw (IO.userError "reject all")
  IO.println "PASS certified candidate selection fixtures"

end AxiomADResearch.FiniteSearch
