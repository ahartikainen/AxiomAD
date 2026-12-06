import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AxiomADResearch.Blocks

open scoped BigOperators
variable {K : Type} [Field K] [DecidableEq K] {m n : Nat}

/-- Check proposed row/column block labels (possibly different sizes and order). -/
def check (A : Matrix (Fin m) (Fin n) K) (r : Fin m → Nat) (c : Fin n → Nat) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (r i = c j ∨ A i j = 0)

theorem check_iff (A : Matrix (Fin m) (Fin n) K) (r : Fin m → Nat) (c : Fin n → Nat) :
    check A r c = true ↔ ∀ i j, r i ≠ c j → A i j = 0 := by
  simp only [check, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]
  constructor
  · intro h i j hne; exact (h i j).resolve_left hne
  · intro h i j; by_cases h' : r i = c j
    · exact Or.inl h'
    · exact Or.inr (h i j h')

/-- With verified labels, only same-block columns need to be visited. -/
def blockAction (A : Matrix (Fin m) (Fin n) K) (r : Fin m → Nat) (c : Fin n → Nat)
    (x : Fin n → K) (i : Fin m) : K := ∑ j ∈ Finset.univ.filter (fun j => r i = c j), A i j * x j

theorem action (A : Matrix (Fin m) (Fin n) K) (r : Fin m → Nat) (c : Fin n → Nat)
    (h : check A r c = true) (x : Fin n → K) : blockAction A r c x = A.mulVec x := by
  funext i
  unfold blockAction Matrix.mulVec dotProduct
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hn : r i ≠ c j := by simpa using hj
  rw [(check_iff A r c).mp h i j hn, zero_mul]

/-- Transposing the matrix just exchanges row and column block labels. -/
theorem transpose_check (A : Matrix (Fin m) (Fin n) K) (r : Fin m → Nat) (c : Fin n → Nat)
    (h : check A r c = true) : check A.transpose c r = true := by
  apply (check_iff _ _ _).mpr
  intro j i hne
  exact (check_iff A r c).mp h i j (Ne.symm hne)

/-- A band is another explicitly guarded support pattern, valid for rectangular matrices. -/
def bandCheck (A : Matrix (Fin m) (Fin n) K) (lower upper : Nat) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j =>
    decide ((i.val ≤ j.val + lower ∧ j.val ≤ i.val + upper) ∨ A i j = 0)

theorem band_action (A : Matrix (Fin m) (Fin n) K) (lower upper : Nat)
    (h : bandCheck A lower upper = true) (x : Fin n → K) (i : Fin m) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val ≤ j.val + lower ∧ j.val ≤ i.val + upper),
      A i j * x j) = A.mulVec x i := by
  simp only [bandCheck, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq] at h
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hn : ¬ (i.val ≤ j.val + lower ∧ j.val ≤ i.val + upper) := by simpa using hj
  rw [(h i j).resolve_left hn, zero_mul]

#eval do
  let a : Matrix (Fin 4) (Fin 4) ℚ := fun i j => if i.val % 2 == j.val % 2 then 1 else 0
  unless check a (fun i => i.val % 2) (fun j => j.val % 2) do throw (IO.userError "blocks")
  unless !check a Fin.val Fin.val do throw (IO.userError "false blocks")
  unless !bandCheck a 1 1 do throw (IO.userError "false band")
  unless bandCheck a 2 2 do throw (IO.userError "band")
  IO.println "PASS block and band label fixtures"

end AxiomADResearch.Blocks
