import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AxiomADResearch.ApproximateOperator

open scoped BigOperators

/-- Exact-real componentwise absolute residual bound. This may be supplied by
low-rank, sparse or approximate Kronecker factorization. -/
def rowBound {I J : Type} [Fintype J] (A P : Matrix I J Real) (i : I) : Real :=
  ∑ j : J, |A i j - P i j|

theorem action_error {I J : Type} [Fintype J] (A P : Matrix I J Real) (x : J → Real)
    (s : Real) (hx : ∀ j, |x j| ≤ s) (i : I) :
    |A.mulVec x i - P.mulVec x i| ≤ rowBound A P i * s := by
  have he : A.mulVec x i - P.mulVec x i = ∑ j : J, (A i j - P i j) * x j := by
    simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ j : J, |(A i j - P i j) * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : J, |A i j - P i j| * s := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = _ := by rw [rowBound, Finset.sum_mul]

/-- A reverse-action certificate needs column bounds (row bounds of the
transpose); a forward residual certificate alone is not sufficient. -/
theorem adjoint_error {I J : Type} [Fintype I] (A P : Matrix I J Real) (w : I → Real)
    (s : Real) (hw : ∀ i, |w i| ≤ s) (j : J) :
    |A.transpose.mulVec w j - P.transpose.mulVec w j| ≤ (∑ i : I, |A i j - P i j|) * s := by
  exact action_error A.transpose P.transpose w s hw j

/-- Separate approximation from finite-precision execution. Given an actual
local output enclosure, the two error budgets add. -/
theorem combined_error {I J : Type} [Fintype J] (A P : Matrix I J Real) (x : J → Real)
    (s : Real) (hx : ∀ j, |x j| ≤ s) (i : I) (y ε : Real)
    (hr : |P.mulVec x i - y| ≤ ε) :
    |A.mulVec x i - y| ≤ rowBound A P i * s + ε := by
  calc
    _ = |(A.mulVec x i - P.mulVec x i) + (P.mulVec x i - y)| := by congr 1; ring
    _ ≤ |A.mulVec x i - P.mulVec x i| + |P.mulVec x i - y| := abs_add_le _ _
    _ ≤ _ := add_le_add (action_error A P x s hx i) hr

/-- A caller may use this gate only with certified bounds. -/
theorem tolerance_gate {I J : Type} [Fintype J] (A P : Matrix I J Real) (x : J → Real)
    (s : Real) (hx : ∀ j, |x j| ≤ s) (i : I) (y ε tol : Real)
    (hr : |P.mulVec x i - y| ≤ ε) (h : rowBound A P i * s + ε ≤ tol) :
    |A.mulVec x i - y| ≤ tol := le_trans (combined_error A P x s hx i y ε hr) h

end AxiomADResearch.ApproximateOperator
