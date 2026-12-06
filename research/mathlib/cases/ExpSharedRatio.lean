import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

/-- Remove two exponentials and a division in exact-real arithmetic. -/
theorem exp_ratio_rewrite (x y : Real) :
    Real.exp x / Real.exp y = Real.exp (x - y) :=
  (Real.exp_sub x y).symm

end AxiomADResearch
