import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace AxiomADResearch

open scoped BigOperators

theorem tanh_output_jvp (x : Real) :
    HasDerivAt Real.tanh (1 - (Real.tanh x)^2) x := by
  have hn : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hd := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hn
  rw [show Real.tanh = (fun t => Real.sinh t / Real.cosh t) from funext Real.tanh_eq_sinh_div_cosh]
  apply hd.congr_deriv
  field_simp [hn]

theorem tanh_negative_symmetry (x : Real) : Real.tanh (-x) = -Real.tanh x := by
  simp [Real.tanh_eq_sinh_div_cosh, neg_div]

end AxiomADResearch
