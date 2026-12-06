import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem exp_derivative (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x :=
  Real.hasDerivAt_exp x

end AxiomADResearch
