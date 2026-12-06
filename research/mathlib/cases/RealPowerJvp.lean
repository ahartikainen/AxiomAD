import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace AxiomADResearch

theorem fixed_real_power_jvp (x p : Real) (hx : 0 < x) :
    HasDerivAt (fun t : Real => t ^ p) (p * x ^ (p - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))

end AxiomADResearch
