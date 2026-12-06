import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

/-- A fixed gather has a scatter-add transpose, including repeated indices. -/
theorem gather_scatter_adjoint {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (g : I → J) (x : J → Real) (w : I → Real) :
    (∑ i : I, w i * x (g i)) =
      (∑ j : J, (∑ i : I, (if g i = j then w i else 0)) * x j) := by
  symm
  calc
    _ = (∑ j : J, ∑ i : I, (if g i = j then w i else 0) * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    _ = (∑ i : I, ∑ j : J, (if g i = j then w i else 0) * x j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (g i)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

end AxiomADResearch
