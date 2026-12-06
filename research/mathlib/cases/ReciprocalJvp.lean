import Mathlib.Analysis.Calculus.Deriv.Inv

namespace AxiomADResearch

theorem reciprocal_composed_jvp (f : Real -> Real) (df x : Real)
    (hf : HasDerivAt f df x) (hx : f x ≠ 0) :
    HasDerivAt (fun t => (f t)⁻¹) (-df / (f x)^2) x :=
  hf.fun_inv hx

end AxiomADResearch
