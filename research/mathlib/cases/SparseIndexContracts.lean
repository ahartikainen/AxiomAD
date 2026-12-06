import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Prod

namespace AxiomADResearch

open scoped BigOperators

/-- An explicitly certified zero complement permits the sparse contraction. -/
theorem sparse_row_matvec {I J : Type} [Fintype J] (A : Matrix I J Real) (x : J → Real)
    (support : I → Finset J) (hz : ∀ i j, j ∉ support i → A i j = 0) (i : I) :
    A.mulVec x i = ∑ j ∈ support i, A i j * x j := by
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [hz i j hj, zero_mul])

/-- Independent blocks may be applied without touching off-block entries. -/
theorem block_diagonal_action {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (A : J → Matrix I I Real) (x : I × J → Real) (i : I) (j : J) :
    (Matrix.blockDiagonal A).mulVec x (i,j) = (A j).mulVec (fun k => x (k,j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single j]
  · simp [Matrix.blockDiagonal]
  · intro l _ hl
    simp [Matrix.blockDiagonal, Ne.symm hl]
  · simp

end AxiomADResearch
