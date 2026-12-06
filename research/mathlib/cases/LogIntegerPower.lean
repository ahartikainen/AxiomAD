import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem log_integer_power_rewrite (x : Real) (n : Nat) (_hx : 0 < x) :
    Real.log (x ^ n) = (n : Real) * Real.log x := by
  exact Real.log_pow x n

end AxiomADResearch
