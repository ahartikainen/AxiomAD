import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace AxiomADResearch

theorem sqrt_composed_jvp (f : Real -> Real) (df x : Real)
    (hf : HasDerivAt f df x) (hx : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t))
      (df / (2 * Real.sqrt (f x))) x :=
  hf.sqrt (ne_of_gt hx)

end AxiomADResearch
