import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem gram_symmetric {I J : Type} [Fintype J] (A : Matrix I J Real) :
    (A * A.transpose).transpose = A * A.transpose := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

end AxiomADResearch
