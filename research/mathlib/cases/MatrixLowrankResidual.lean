import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

theorem matrix_lowrank_residual_action {I J K : Type} [Fintype J] [Fintype K]
    (U : Matrix I K Real) (V : Matrix K J Real) (R : Matrix I J Real) (x : J -> Real) :
    (U * V + R).mulVec x = U.mulVec (V.mulVec x) + R.mulVec x := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]

end AxiomADResearch
