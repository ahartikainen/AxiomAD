import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem exp_composed_jvp (f : Real -> Real) (df x : Real)
    (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => Real.exp (f t)) (Real.exp (f x) * df) x := hf.exp

theorem log_composed_jvp (f : Real -> Real) (df x : Real)
    (hf : HasDerivAt f df x) (hx : 0 < f x) :
    HasDerivAt (fun t => Real.log (f t)) (df / f x) x :=
  hf.log (ne_of_gt hx)

end AxiomADResearch
