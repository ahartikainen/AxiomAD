import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

/-- Restrict to the positive domain of the ordinary real logarithm. -/
theorem log_product_rewrite (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.log_mul (ne_of_gt hx) (ne_of_gt hy)

end AxiomADResearch
