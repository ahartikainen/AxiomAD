import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch

open scoped BigOperators

open Filter
open scoped Topology

private theorem eventually_ne_real (a b : Real → Real) (x : Real)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h : a x ≠ b x) :
    ∀ᶠ t in nhds x, a t ≠ b t := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · filter_upwards [ha.eventually_lt hb hlt] with t ht
    exact ne_of_lt ht
  · filter_upwards [hb.eventually_lt ha hgt] with t ht
    exact ne_of_gt ht

theorem eq_guard_separated_jvp (a b f g : Real → Real) (x dg : Real)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h : a x ≠ b x)
    (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => if a t = b t then f t else g t) dg x := by
  apply hg.congr_of_eventuallyEq
  filter_upwards [eventually_ne_real a b x ha hb h] with t ht
  simp [ht]

theorem ne_guard_separated_jvp (a b f g : Real → Real) (x df : Real)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h : a x ≠ b x)
    (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => if a t ≠ b t then f t else g t) df x := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [eventually_ne_real a b x ha hb h] with t ht
  simp [ht]

theorem eq_guard_identical_jvp (a b f g : Real → Real) (x df : Real)
    (h : a =ᶠ[nhds x] b) (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => if a t = b t then f t else g t) df x := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [h] with t ht
  simp [ht]

theorem boolean_not_branch (p : Bool) (a b : Real) :
    (if !p then a else b) = (if p then b else a) := by
  cases p <;> rfl

end AxiomADResearch
