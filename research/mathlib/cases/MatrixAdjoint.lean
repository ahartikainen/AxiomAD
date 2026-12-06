import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

/-- An adjoint contract for matrix-free matvec differentiation. -/
theorem matvec_adjoint_real {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J Real) (v : J -> Real) (w : I -> Real) :
    dotProduct (A.mulVec v) w = dotProduct v (A.transpose.mulVec w) := by
  rw [dotProduct_comm (A.mulVec v) w]
  exact (Matrix.dotProduct_transpose_mulVec A v w).symm

end AxiomADResearch
