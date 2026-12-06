import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

/-- A valid center has zero sum of deviations. The identity avoids raw moments. -/
theorem normal_centered_moments {I : Type} (s : Finset I) (y : I -> Real) (c mu : Real)
    (hc : (∑ i ∈ s, (y i - c)) = 0) :
    (∑ i ∈ s, (y i - mu)^2) =
      (∑ i ∈ s, (y i - c)^2) + (s.card : Real) * (c - mu)^2 := by
  calc
    (∑ i ∈ s, (y i - mu)^2) =
        (∑ i ∈ s, ((y i - c)^2 + (2 * (c - mu)) * (y i - c) + (c - mu)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hc,
        mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

end AxiomADResearch
