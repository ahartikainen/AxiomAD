import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

/-- Exact-real identity behind the positive branch of a stable softplus.
No claim about machine arithmetic, overflow, or rounding error. -/
theorem softplus_rewrite (x : ℝ) :
    Real.log (1 + Real.exp x) = x + Real.log (1 + Real.exp (-x)) := by
  have h : Real.exp x * (1 + Real.exp (-x)) = 1 + Real.exp x := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  calc
    Real.log (1 + Real.exp x) = Real.log (Real.exp x * (1 + Real.exp (-x))) :=
      congrArg Real.log h.symm
    _ = Real.log (Real.exp x) + Real.log (1 + Real.exp (-x)) :=
      Real.log_mul (ne_of_gt (Real.exp_pos x)) (by positivity)
    _ = x + Real.log (1 + Real.exp (-x)) := by rw [Real.log_exp]

end AxiomADResearch
