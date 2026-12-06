import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem transpose_product_rewrite {I J K : Type} [Fintype J]
    (A : Matrix I J Real) (B : Matrix J K Real) :
    (A * B).transpose = B.transpose * A.transpose := Matrix.transpose_mul A B

theorem transpose_twice_rewrite {I J : Type} (A : Matrix I J Real) :
    A.transpose.transpose = A := by simp

end AxiomADResearch
