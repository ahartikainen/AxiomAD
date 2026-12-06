import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

theorem sigmoid_shared_exp (x : Real) :
    1 / (1 + Real.exp (-x)) = Real.exp x / (1 + Real.exp x) := by
  have h : Real.exp x * (1 + Real.exp (-x)) = 1 + Real.exp x := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  simpa using h.symm

end AxiomADResearch
