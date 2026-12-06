import Mathlib.Analysis.Calculus.Deriv.Pow

namespace AxiomADResearch

theorem integer_power_composed_jvp (f : Real -> Real) (df x : Real) (n : Nat)
    (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => f t ^ n) ((n : Real) * f x ^ (n - 1) * df) x :=
  hf.fun_pow n

end AxiomADResearch
