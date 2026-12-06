import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- If the primal tangent and the transposed system have been solved, their
contraction can be evaluated without differentiating elimination operations. -/
theorem linear_solve_adjoint_contract {I J : Type} [Fintype I] [Fintype J]
    (A dA : Matrix I J Real) (z dz w : J → Real) (db l : I → Real)
    (ht : A.mulVec dz = db - dA.mulVec z) (hl : A.transpose.mulVec l = w) :
    dotProduct dz w = dotProduct l (db - dA.mulVec z) := by
  rw [← hl, Matrix.dotProduct_transpose_mulVec, ht]

theorem linear_solve_matrix_contraction {I J : Type} [Fintype I] [Fintype J]
    (dA : Matrix I J Real) (z : J → Real) (l : I → Real) :
    dotProduct l (dA.mulVec z) = ∑ i : I, ∑ j : J, (l i * z j) * dA i j := by
  simp only [dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end AxiomADResearch
