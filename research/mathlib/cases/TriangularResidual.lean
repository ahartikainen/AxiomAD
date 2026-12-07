import TriangularSubstitution
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.TriangularResidual
open scoped BigOperators
open TriangularSubstitution

/-- A componentwise enclosure, computable using just the residual and the
absolute packed coefficients; no exact solution or inverse is needed. -/
noncomputable def bound : {n : Nat} → Triangle ℝ n → (Fin n → ℝ) → Fin n → ℝ
  | 0, .empty, _ => Fin.elim0
  | _, .extend a row d _, r =>
    let e := bound a (fun i => r i.castSucc)
    Fin.snoc e ((|r (Fin.last _)| + ∑ i, |row i| * e i) / |d|)

theorem bound_sound {n : Nat} (a : Triangle ℝ n) (r : Fin n → ℝ) (i : Fin n) :
    |solve a r i| ≤ bound a r i := by
  induction a with
  | empty => exact Fin.elim0 i
  | @extend n a row d hd ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [solve,bound,Fin.snoc_last,abs_div]
      apply div_le_div_of_nonneg_right _ (abs_nonneg d)
      calc
        _ ≤ |r (Fin.last n)| + |∑ j, row j * solve a (fun k => r k.castSucc) j| := abs_sub _ _
        _ ≤ _ := by
          apply add_le_add_right
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (ih _ j) (abs_nonneg _)
    · simp only [solve,bound,Fin.snoc_castSucc]
      exact ih _ j

theorem bound_nonnegative {n : Nat} (a : Triangle ℝ n) (r : Fin n → ℝ) (i : Fin n) :
    0 ≤ bound a r i := (abs_nonneg _).trans (bound_sound a r i)

theorem action_sub {n : Nat} (a : Triangle ℝ n) (x y : Fin n → ℝ) :
    action a (fun i => x i-y i) = fun i => action a x i-action a y i := by
  induction a with
  | empty => funext i; exact Fin.elim0 i
  | @extend n a row d hd ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [action,Fin.snoc_last,mul_sub,Finset.sum_sub_distrib]
      ring
    · simp only [action,Fin.snoc_castSucc]
      exact congrFun (ih (fun k => x k.castSucc) (fun k => y k.castSucc)) j

theorem residual_error {n : Nat} (a : Triangle ℝ n) (b z zhat : Fin n → ℝ)
    (h : action a z = b) (i : Fin n) :
    |z i - zhat i| ≤ bound a (fun j => b j-action a zhat j) i := by
  have hr : action a (fun j => z j-zhat j) = fun j => b j-action a zhat j := by
    rw [action_sub,h]
  have he := congrArg (solve a) hr
  rw [solve_action] at he
  have hi := congrFun he i
  rw [hi]
  exact bound_sound a _ i

end AxiomADResearch.TriangularResidual
