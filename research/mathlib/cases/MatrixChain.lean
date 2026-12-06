import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

/-- Retain a matrix-free composition instead of forming a dense product. -/
theorem matrix_chain_matvec {I J K : Type} [Fintype J] [Fintype K]
    (A : Matrix I J Real) (B : Matrix J K Real) (x : K -> Real) :
    (A * B).mulVec x = A.mulVec (B.mulVec x) :=
  (Matrix.mulVec_mulVec x A B).symm

end AxiomADResearch
