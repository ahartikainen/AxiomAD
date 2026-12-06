import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Fintype.Prod

namespace AxiomADResearch

open scoped BigOperators

open scoped Kronecker

/-- (A kron B) vec(X) = vec(B X A^T), where pair (j,l) denotes X(l,j).
The index convention must be preserved by lowering. -/
theorem kronecker_separable_action {I J K L : Type} [Fintype J] [Fintype L]
    (A : Matrix I J Real) (B : Matrix K L Real) (X : Matrix L J Real) (i : I) (k : K) :
    (A ⊗ₖ B).mulVec (fun p : J × L => X p.2 p.1) (i,k) =
      (B * X * A.transpose) k i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kronecker_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

end AxiomADResearch
