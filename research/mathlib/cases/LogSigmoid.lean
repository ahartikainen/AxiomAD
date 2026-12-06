import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

theorem log_sigmoid_softplus (x : Real) :
    Real.log (1 / (1 + Real.exp (-x))) = -Real.log (1 + Real.exp (-x)) := by
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub]

end AxiomADResearch
