import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace AxiomADResearch

theorem sqrt_positive_square (x : Real) (hx : 0 ≤ x) :
    Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx

theorem square_of_sqrt (x : Real) (hx : 0 ≤ x) :
    Real.sqrt x ^ 2 = x := Real.sq_sqrt hx

end AxiomADResearch
