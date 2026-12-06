import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

namespace AxiomADResearch

open scoped BigOperators

theorem bdf_residual_tangent {I J : Type} (s : Finset J) (a0 h x : Real) (a : J → Real)
    (y : Real → I → Real) (old : J → Real → I → Real) (rhs : Real → I → Real)
    (dy dr : I → Real) (dold : J → I → Real)
    (hy : ∀ i, HasDerivAt (fun t => y t i) (dy i) x)
    (ho : ∀ j ∈ s, ∀ i, HasDerivAt (fun t => old j t i) (dold j i) x)
    (hr : ∀ i, HasDerivAt (fun t => rhs t i) (dr i) x)
    (he : ∀ t i, a0 * y t i + (∑ j ∈ s, a j * old j t i) = h * rhs t i) (i : I) :
    a0 * dy i + (∑ j ∈ s, a j * dold j i) = h * dr i := by
  have hl := ((hy i).const_mul a0).fun_add
      (HasDerivAt.fun_sum (fun j hj => (ho j hj i).const_mul (a j)))
  have hright : HasDerivAt (fun t => a0 * y t i + (∑ j ∈ s, a j * old j t i)) (h * dr i) x := by
    simpa only [he] using (hr i).const_mul h
  exact hl.unique hright

theorem bdf_implicit_matrix_tangent {I : Type} [Fintype I]
    (a0 h : Real) (J : Matrix I I Real) (dy fp past : I → Real)
    (he : ∀ i, a0 * dy i + past i = h * (J.mulVec dy i + fp i)) (i : I) :
    a0 * dy i - h * J.mulVec dy i = h * fp i - past i := by
  have hi := he i
  linarith

end AxiomADResearch
