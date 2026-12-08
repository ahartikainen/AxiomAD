import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace AxiomADResearch.StorageToleranceContracts
open scoped BigOperators

/-- An upper error enclosure compared with a lower tolerance enclosure is
    sufficient for exact-real per-word admission. Machine enclosure is separate. -/
theorem outward_admission (x y atol rtol upper lower : ℝ)
    (he : |x-y| ≤ upper) (hb : lower ≤ atol+rtol*|x|) (h : upper ≤ lower) :
    |x-y| ≤ atol+rtol*|x| := he.trans (h.trans hb)

/-- How a per-word budget propagates through an exact dot product. This
    is a data perturbation bound, not a floating-point evaluation bound. -/
theorem prediction_error {I : Type} (ix : Finset I) (x y w : I → ℝ)
    (atol rtol : ℝ) (h : ∀ i ∈ ix, |x i-y i| ≤ atol+rtol*|x i|) :
    |(∑ i ∈ ix, x i*w i)-(∑ i ∈ ix, y i*w i)| ≤
      ∑ i ∈ ix, (atol+rtol*|x i|)*|w i| := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

end AxiomADResearch.StorageToleranceContracts
