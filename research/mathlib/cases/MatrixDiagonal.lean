import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem diagonal_left_scale {I J : Type} [Fintype I] [DecidableEq I]
    (d : I -> Real) (A : Matrix I J Real) (i : I) (j : J) :
    (Matrix.diagonal d * A) i j = d i * A i j := Matrix.diagonal_mul d A i j

theorem diagonal_right_scale {I J : Type} [Fintype J] [DecidableEq J]
    (d : J -> Real) (A : Matrix I J Real) (i : I) (j : J) :
    (A * Matrix.diagonal d) i j = A i j * d j := Matrix.mul_diagonal d A i j

end AxiomADResearch
