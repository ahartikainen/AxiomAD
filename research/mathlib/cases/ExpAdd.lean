import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

/-- Factor an exponential of a sum. Exact real arithmetic only. -/
theorem exp_add_rewrite (x y : ℝ) :
    Real.exp (x + y) = Real.exp x * Real.exp y := Real.exp_add x y

end AxiomADResearch
