import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

namespace AxiomADResearch

open scoped BigOperators

open MeasureTheory Set

theorem log_survival_integral_jvp (density : Real → Real) (x : Real)
    (hi : Integrable density) (hc : Continuous density)
    (hp : 0 < ∫ t in Ioi x, density t) :
    HasDerivAt (fun y => Real.log (∫ t in Ioi y, density t))
      (-density x / (∫ t in Ioi x, density t)) x := by
  have hconst : (fun y => ∫ t in Ioi y, density t) =
      (fun y => (∫ t in Ioi x, density t) - ∫ t in x..y, density t) := by
    funext y
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := x) (b := y) hi.integrableOn hi.integrableOn
    linarith
  have hd := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable x x) (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt
  have hs : HasDerivAt (fun y => ∫ t in Ioi y, density t) (-density x) x := by
    rw [hconst]
    exact hd.const_sub _
  exact hs.log (ne_of_gt hp)

noncomputable def studentDensity (nu mu sigma c y : Real) : Real :=
  c / sigma * (1 + ((y - mu) / sigma)^2 / nu) ^ (-(nu + 1) / 2)

theorem student_t_fixed_tail_jvp (nu mu sigma c x : Real)
    (hi : Integrable (studentDensity nu mu sigma c))
    (hc : Continuous (studentDensity nu mu sigma c))
    (hp : 0 < ∫ t in Ioi x, studentDensity nu mu sigma c t) :
    HasDerivAt (fun y => Real.log (∫ t in Ioi y, studentDensity nu mu sigma c t))
      (-studentDensity nu mu sigma c x / (∫ t in Ioi x, studentDensity nu mu sigma c t)) x :=
  log_survival_integral_jvp _ _ hi hc hp

end AxiomADResearch
