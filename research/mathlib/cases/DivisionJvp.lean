import Mathlib.Analysis.Calculus.Deriv.Inv

namespace AxiomADResearch

theorem quotient_composed_jvp (f g : Real -> Real) (df dg x : Real)
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) (hx : g x ≠ 0) :
    HasDerivAt (fun t => f t / g t)
      ((df * g x - f x * dg) / (g x)^2) x :=
  hf.fun_div hg hx

end AxiomADResearch
