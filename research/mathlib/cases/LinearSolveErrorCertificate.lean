import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace AxiomADResearch

open scoped BigOperators

noncomputable def vectorL1 {I : Type} [Fintype I] (x : I → Real) : Real :=
  ∑ i : I, |x i|

theorem vectorL1_nonneg {I : Type} [Fintype I] (x : I → Real) : 0 ≤ vectorL1 x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem vectorL1_zero {I : Type} [Fintype I] (x : I → Real) (h : vectorL1 x = 0) : x = 0 := by
  funext i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (x j))).mp h i (Finset.mem_univ _)
  exact abs_eq_zero.mp hz

theorem vectorL1_add {I : Type} [Fintype I] (x y : I → Real) :
    vectorL1 (x+y) ≤ vectorL1 x + vectorL1 y := by
  unfold vectorL1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)

/-- A column-sum certificate bounds the induced l1 norm. -/
theorem matrixL1_bound {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J Real) (x : J → Real) (c : Real)
    (h : ∀ j, (∑ i : I, |A i j|) ≤ c) : vectorL1 (A.mulVec x) ≤ c * vectorL1 x := by
  unfold vectorL1
  calc
    _ ≤ ∑ i : I, ∑ j : J, |A i j| * |x j| := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Matrix.mulVec, dotProduct, abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun j => A i j * x j) Finset.univ)
    _ = ∑ j : J, (∑ i : I, |A i j|) * |x j| := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ j : J, c * |x j| :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A certificate for any proposed solution and approximate inverse B.
If the induced l1 norm of I-BA is at most q<1, the residual gives an
absolute forward-error bound, without assuming that B is an exact inverse.
A and B are exact mathematical matrices here; checking the bounds using
rounded arithmetic requires outward error enclosures. -/
theorem linear_solve_error_certificate {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I Real) (b z zhat : I → Real) (q : Real)
    (hz : A.mulVec z = b) (hq : q < 1)
    (hB : ∀ j, (∑ i : I, |(1 - B*A) i j|) ≤ q) :
    vectorL1 (z-zhat) ≤ vectorL1 (B.mulVec (b-A.mulVec zhat)) / (1-q) := by
  let e := z-zhat
  have hres : B.mulVec (b-A.mulVec zhat) = (B*A).mulVec e := by
    rw [← hz, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have he : e = B.mulVec (b-A.mulVec zhat) + (1-B*A).mulVec e := by
    rw [hres, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have h := vectorL1_add (B.mulVec (b-A.mulVec zhat)) ((1-B*A).mulVec e)
  rw [← he] at h
  have h2 := matrixL1_bound (1-B*A) e q hB
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  change vectorL1 e * (1-q) ≤ _
  linarith

/-- The same residual certificate rules out two different solutions. -/
theorem certified_solve_unique {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I Real) (q : Real) (hq : q < 1)
    (hB : ∀ j, (∑ i : I, |(1-B*A) i j|) ≤ q) : Function.Injective A.mulVec := by
  intro x y he
  have h := linear_solve_error_certificate A B (A.mulVec y) x y q he hq hB
  have h0 : vectorL1 (x-y) = 0 := by
    apply le_antisymm _ (vectorL1_nonneg _)
    simpa [sub_self, Matrix.mulVec_zero, vectorL1] using h
  exact sub_eq_zero.mp (vectorL1_zero _ h0)

end AxiomADResearch
