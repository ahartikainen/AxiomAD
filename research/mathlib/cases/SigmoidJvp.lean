import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AxiomADResearch

theorem sigmoid_derivative_shared (x : Real) :
    HasDerivAt (fun t : Real => Real.exp t / (1 + Real.exp t))
      (Real.exp x / (1 + Real.exp x)^2) x := by
  have h : (1 + Real.exp x) ≠ 0 := by positivity
  have hd := (Real.hasDerivAt_exp x).fun_div ((Real.hasDerivAt_exp x).const_add 1) h
  convert hd using 1 <;> ring

end AxiomADResearch
