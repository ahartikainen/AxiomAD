import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

/-- Strict separation and continuity certify that the taken branch is locally
constant. This is not a derivative rule at a guard equality. -/
theorem branch_lt_true_jvp (a b f g : Real → Real) (x df : Real)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h : a x < b x)
    (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => if a t < b t then f t else g t) df x := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [ha.eventually_lt hb h] with t ht
  simp [ht]

theorem branch_lt_false_jvp (a b f g : Real → Real) (x dg : Real)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h : b x < a x)
    (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => if a t < b t then f t else g t) dg x := by
  apply hg.congr_of_eventuallyEq
  filter_upwards [hb.eventually_lt ha h] with t ht
  simp [not_lt_of_ge (le_of_lt ht)]

end AxiomADResearch
