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

/-- Q is a collection of solved columns A Q = U. c solves the small
correction system c + V Q c = V y. Then y-Qc solves the updated system. -/
theorem woodbury_solve_certificate {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I I Real) (U Q : Matrix I J Real) (V : Matrix J I Real)
    (b y : I → Real) (c : J → Real)
    (hy : A.mulVec y = b) (hQ : A * Q = U)
    (hc : c + V.mulVec (Q.mulVec c) = V.mulVec y) :
    (A + U * V).mulVec (y - Q.mulVec c) = b := by
  have hv : V.mulVec y - V.mulVec (Q.mulVec c) = c := by
    rw [← hc]
    abel
  rw [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec c A Q, hQ, hy,
      ← Matrix.mulVec_mulVec (y - Q.mulVec c) U V, Matrix.mulVec_sub, hv]
  abel

end AxiomADResearch
