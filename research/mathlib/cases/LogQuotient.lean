import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem log_quotient_rewrite (x y : Real) (hx : 0 < x) (hy : 0 < y) :
    Real.log (x / y) = Real.log x - Real.log y :=
  Real.log_div (ne_of_gt hx) (ne_of_gt hy)

end AxiomADResearch
