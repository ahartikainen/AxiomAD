import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace AxiomADResearch

open scoped BigOperators

theorem log10_shared_scale (x : Real) : Real.logb 10 x = Real.log x * (Real.log 10)⁻¹ := by
  rw [Real.logb, div_eq_mul_inv]

theorem log10_classical_jvp (x : Real) (hx : 0 < x) :
    HasDerivAt (Real.logb 10) (1 / (x * Real.log 10)) x := by
  have h := (Real.hasDerivAt_log (ne_of_gt hx)).div_const (Real.log 10)
  change HasDerivAt (fun t => Real.log t / Real.log 10) (1 / (x * Real.log 10)) x
  apply h.congr_deriv
  simp only [div_eq_mul_inv, mul_inv_rev, mul_comm, one_mul]

end AxiomADResearch
