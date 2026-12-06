import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum

namespace AxiomADResearch

open scoped BigOperators

open Matrix
open scoped Kronecker

/-- Avoid constructing L L^T or its determinant once the positive triangular
factor is available. -/
theorem cholesky_logdet_diagonal {I : Type} [Fintype I] [DecidableEq I] [LinearOrder I]
    (L : Matrix I I Real) (ht : L.IsLowerTriangular) (hp : ∀ i, 0 < L i i) :
    Real.log (L * L.transpose).det = 2 * (∑ i : I, Real.log (L i i)) := by
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular L ht, ← pow_two,
      Real.log_pow, Real.log_prod (fun i _ => ne_of_gt (hp i))]
  norm_num

theorem block_diagonal_logdet {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : J → Matrix I I Real) (hp : ∀ j, 0 < (A j).det) :
    Real.log (Matrix.blockDiagonal A).det = ∑ j : J, Real.log (A j).det := by
  rw [Matrix.det_blockDiagonal, Real.log_prod (fun j _ => ne_of_gt (hp j))]

theorem kronecker_logdet {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I Real) (B : Matrix J J Real) (ha : 0 < A.det) (hb : 0 < B.det) :
    Real.log (A ⊗ₖ B).det =
      (Fintype.card J : Real) * Real.log A.det + (Fintype.card I : Real) * Real.log B.det := by
  rw [Matrix.det_kronecker, Real.log_mul (pow_ne_zero _ (ne_of_gt ha)) (pow_ne_zero _ (ne_of_gt hb)),
      Real.log_pow, Real.log_pow]

theorem lowrank_logdet_reduction {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I Real) (U : Matrix I J Real) (V : Matrix J I Real)
    (ha : 0 < A.det) (hs : 0 < (1 + V * A⁻¹ * U).det) :
    Real.log (A + U * V).det = Real.log A.det + Real.log (1 + V * A⁻¹ * U).det := by
  rw [Matrix.det_add_mul U V (isUnit_iff_ne_zero.mpr (ne_of_gt ha)),
      Real.log_mul (ne_of_gt ha) (ne_of_gt hs)]

end AxiomADResearch
