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

theorem eigenpair_tangent_equation {I : Type} [Fintype I]
    (A : Real → Matrix I I Real) (q : Real → I → Real) (l : Real → Real)
    (dA : Matrix I I Real) (dq : I → Real) (dl x : Real)
    (ha : ∀ i j, HasDerivAt (fun t => A t i j) (dA i j) x)
    (hq : ∀ j, HasDerivAt (fun t => q t j) (dq j) x)
    (hl : HasDerivAt l dl x)
    (he : ∀ t i, (A t).mulVec (q t) i = l t * q t i) :
    dA.mulVec (q x) + (A x).mulVec dq = fun i => dl * q x i + l x * dq i := by
  funext i
  have hsum : HasDerivAt (fun t => (A t).mulVec (q t) i)
      (dA.mulVec (q x) i + (A x).mulVec dq i) x := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (fun j _ => (ha i j).fun_mul (hq j))
  have hr : HasDerivAt (fun t => (A t).mulVec (q t) i) (dl * q x i + l x * dq i) x := by
    simpa only [he] using hl.fun_mul (hq i)
  exact hsum.unique hr

private theorem eigen_contract {I : Type} [Fintype I] (A dA : Matrix I I Real)
    (p q dq : I → Real) (l m dl : Real)
    (hs : A.transpose = A) (hp : A.mulVec p = fun i => m * p i)
    (ht : dA.mulVec q + A.mulVec dq = fun i => dl * q i + l * dq i) :
    dotProduct p (dA.mulVec q) = dl * dotProduct p q + (l - m) * dotProduct p dq := by
  have h := congrArg (dotProduct p) ht
  have hpq : dotProduct p (A.mulVec dq) = m * dotProduct p dq := by
    rw [← Matrix.dotProduct_transpose_mulVec A dq p, hs, hp]
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [dotProduct_add, hpq] at h
  have hr : dotProduct p (fun i => dl * q i + l * dq i) =
      dl * dotProduct p q + l * dotProduct p dq := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
  rw [hr] at h
  linarith

theorem symmetric_eigenvalue_score {I : Type} [Fintype I] (A dA : Matrix I I Real)
    (q dq : I → Real) (l dl : Real) (hs : A.transpose = A)
    (hq : A.mulVec q = fun i => l * q i) (hn : dotProduct q q = 1)
    (ht : dA.mulVec q + A.mulVec dq = fun i => dl * q i + l * dq i) :
    dl = dotProduct q (dA.mulVec q) := by
  have h := eigen_contract A dA q q dq l l dl hs hq ht
  simpa [hn] using h.symm

theorem symmetric_eigenvector_gap {I : Type} [Fintype I] (A dA : Matrix I I Real)
    (p q dq : I → Real) (l m dl : Real) (hs : A.transpose = A)
    (hp : A.mulVec p = fun i => m * p i) (ho : dotProduct p q = 0) (hg : l ≠ m)
    (ht : dA.mulVec q + A.mulVec dq = fun i => dl * q i + l * dq i) :
    dotProduct p dq = dotProduct p (dA.mulVec q) / (l - m) := by
  have h := eigen_contract A dA p q dq l m dl hs hp ht
  rw [ho, mul_zero, zero_add] at h
  apply (eq_div_iff (sub_ne_zero.mpr hg)).2
  rw [mul_comm, ← h]

end AxiomADResearch
