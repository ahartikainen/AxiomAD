import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem log_derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx)

end AxiomADResearch
