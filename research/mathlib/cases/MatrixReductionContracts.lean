import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace

namespace AxiomADResearch

open scoped BigOperators

theorem trace_product_contraction {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J Real) (B : Matrix J I Real) :
    Matrix.trace (A * B) = ∑ i : I, ∑ j : J, A i j * B j i := rfl

theorem diagonal_product_contraction {I J : Type} [Fintype J]
    (A : Matrix I J Real) (B : Matrix J I Real) (i : I) :
    (A * B) i i = ∑ j : J, A i j * B j i := rfl

theorem shared_matvec_add {I J : Type} [Fintype J] (A : Matrix I J Real) (x y : J → Real) :
    A.mulVec x + A.mulVec y = A.mulVec (x + y) := (Matrix.mulVec_add A x y).symm

theorem symmetric_quadratic_jvp {I : Type} [Fintype I] (A : Matrix I I Real)
    (q : I → Real → Real) (dq : I → Real) (x : Real) (hs : A.transpose = A)
    (hq : ∀ i, HasDerivAt (q i) (dq i) x) :
    HasDerivAt (fun t => dotProduct (fun i => q i t) (A.mulVec (fun i => q i t)))
      (2 * dotProduct dq (A.mulVec (fun i => q i x))) x := by
  have hm (i : I) : HasDerivAt (fun t => A.mulVec (fun j => q j t) i) (A.mulVec dq i) x := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum (fun j _ => (hq j).const_mul (A i j))
  have h : HasDerivAt (fun t => dotProduct (fun i => q i t) (A.mulVec (fun i => q i t)))
      (dotProduct dq (A.mulVec (fun i => q i x)) + dotProduct (fun i => q i x) (A.mulVec dq)) x := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (fun i _ => (hq i).fun_mul (hm i))
  apply h.congr_deriv
  rw [← Matrix.dotProduct_transpose_mulVec A dq (fun i => q i x), hs]
  ring

end AxiomADResearch
