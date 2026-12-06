import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace AxiomADResearch

open scoped BigOperators

theorem variable_real_power_jvp (f g : Real → Real) (df dg x : Real)
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) (hp : 0 < f x) :
    HasDerivAt (fun t => f t ^ g t)
      (f x ^ g x * ((df / f x) * g x + Real.log (f x) * dg)) x := by
  have h := ((hf.log (ne_of_gt hp)).fun_mul hg).exp
  rw [← Real.rpow_def_of_pos hp] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hp] with t ht
  exact Real.rpow_def_of_pos ht (g t)

end AxiomADResearch
