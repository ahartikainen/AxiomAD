import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

namespace AxiomADResearch

open scoped BigOperators

theorem orthonormal_matvec_norm {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (Q : Matrix I J Real) (v : J → Real) (hq : Q.transpose * Q = 1) :
    dotProduct (Q.mulVec v) (Q.mulVec v) = dotProduct v v := by
  rw [← Matrix.dotProduct_transpose_mulVec Q v (Q.mulVec v), Matrix.mulVec_mulVec, hq, Matrix.one_mulVec]

/-- For X=Q R, cache z and r=y-Qz. If Q^T r=0, the residual norm is
r^T r + ||z-R beta||^2. The residual may be formed stably at setup time. -/
theorem qr_residual_norm_statistics {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (Q : Matrix I J Real) (R : Matrix J J Real) (y r : I → Real) (z beta : J → Real)
    (hq : Q.transpose * Q = 1) (hr : y = r + Q.mulVec z) (ho : Q.transpose.mulVec r = 0) :
    dotProduct (y - (Q * R).mulVec beta) (y - (Q * R).mulVec beta) =
      dotProduct r r + dotProduct (z - R.mulVec beta) (z - R.mulVec beta) := by
  let v := z - R.mulVec beta
  have he : y - (Q * R).mulVec beta = r + Q.mulVec v := by
    rw [hr, ← Matrix.mulVec_mulVec, show v = z - R.mulVec beta from rfl, Matrix.mulVec_sub]
    abel
  have hc : dotProduct r (Q.mulVec v) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec Q v r, ho]
    simp
  rw [he, add_dotProduct, dotProduct_add, dotProduct_add, hc, dotProduct_comm (Q.mulVec v) r, hc,
    orthonormal_matvec_norm Q v hq]
  simp only [add_zero, zero_add, v]

end AxiomADResearch
