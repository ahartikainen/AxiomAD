import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch

open scoped BigOperators

noncomputable def logisticKernel (z : Real) : Real := -z - 2 * Real.log (1 + Real.exp (-z))

theorem logistic_kernel_stable (z : Real) :
    logisticKernel z = -|z| - 2 * Real.log (1 + Real.exp (-|z|)) := by
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz, logisticKernel]
  · rw [abs_of_neg (lt_of_not_ge hz), neg_neg, logisticKernel]
    have he : 1 + Real.exp (-z) = Real.exp (-z) * (1 + Real.exp z) := by
      rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring

theorem logistic_standard_jvp (z : Real) :
    HasDerivAt logisticKernel (2 * (Real.exp (-z) / (1 + Real.exp (-z))) - 1) z := by
  have hn := (hasDerivAt_id z).fun_neg
  have he := hn.exp
  have hsum := he.const_add 1
  have hl := hsum.log (by positivity : 1 + Real.exp (-z) ≠ 0)
  unfold logisticKernel
  apply (hn.fun_sub (hl.const_mul 2)).congr_deriv
  simp only [id_eq, mul_neg, mul_one, neg_div]
  ring

end AxiomADResearch
