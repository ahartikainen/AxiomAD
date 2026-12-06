import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem log_exp_cancel (x : ℝ) : Real.log (Real.exp x) = x :=
  Real.log_exp x

theorem exp_log_cancel (x : ℝ) (hx : 0 < x) : Real.exp (Real.log x) = x :=
  Real.exp_log hx

end AxiomADResearch
