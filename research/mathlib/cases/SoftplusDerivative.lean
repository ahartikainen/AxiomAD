import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

theorem softplus_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp t))
      (Real.exp x / (1 + Real.exp x)) x := by
  have h : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_add 1
  exact h.log (by positivity)

end AxiomADResearch
