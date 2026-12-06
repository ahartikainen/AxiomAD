import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

theorem normal_residual_moments {I : Type} (s : Finset I) (y : I -> Real) (mu : Real) :
    (∑ i ∈ s, (y i - mu)^2) =
      (∑ i ∈ s, (y i)^2) - 2 * mu * (∑ i ∈ s, y i) + (s.card : Real) * mu^2 := by
  calc
    (∑ i ∈ s, (y i - mu)^2) = (∑ i ∈ s, ((y i)^2 - (2 * mu) * y i + mu^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]

end AxiomADResearch
