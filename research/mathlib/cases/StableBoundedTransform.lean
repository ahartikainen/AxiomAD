import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.StableBoundedTransform

noncomputable def sigmoid (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)
noncomputable def complement (x : ℝ) : ℝ := 1 / (1 + Real.exp x)
noncomputable def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

theorem complement_sum (x : ℝ) : sigmoid x + complement x = 1 := by
  unfold sigmoid complement
  field_simp
  ring

theorem sigmoid_negative (x : ℝ) : sigmoid (-x) = complement x := by
  unfold sigmoid complement
  rw [Real.exp_neg]
  field_simp
  ring

theorem sigmoid_derivative (x : ℝ) : HasDerivAt sigmoid (sigmoid x * complement x) x := by
  have h : 1 + Real.exp x ≠ 0 := by positivity
  have hd := (Real.hasDerivAt_exp x).fun_div ((Real.hasDerivAt_exp x).const_add 1) h
  change HasDerivAt (fun t => Real.exp t / (1 + Real.exp t)) (sigmoid x * complement x) x
  convert hd using 1
  unfold sigmoid complement
  field_simp
  ring

theorem complement_derivative (x : ℝ) : HasDerivAt complement (-(sigmoid x * complement x)) x := by
  have h : complement = fun t => 1 - sigmoid t := by
    funext t
    have ht := complement_sum t
    linarith
  have hd := (sigmoid_derivative x).const_sub 1
  rw [← h] at hd
  exact hd

theorem sigmoid_slope_derivative (x : ℝ) :
    HasDerivAt (fun t => sigmoid t * complement t)
      (sigmoid x * complement x * (complement x - sigmoid x)) x := by
  convert (sigmoid_derivative x).mul (complement_derivative x) using 1
  ring

theorem softplus_derivative (x : ℝ) : HasDerivAt softplus (sigmoid x) x := by
  exact ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)

theorem bounded_derivative (lo hi x : ℝ) :
    HasDerivAt (fun t => lo + (hi-lo)*sigmoid t) ((hi-lo)*sigmoid x*complement x) x := by
  convert ((sigmoid_derivative x).const_mul (hi-lo)).const_add lo using 1
  ring

theorem bounded_logjac (lo hi x : ℝ) (h : lo < hi) :
    Real.log ((hi-lo)*sigmoid x*complement x) =
      Real.log (hi-lo) - softplus x - softplus (-x) := by
  have hp : 0 < sigmoid x := by unfold sigmoid; positivity
  have hq : 0 < complement x := by unfold complement; positivity
  have hd : 0 < hi-lo := sub_pos.mpr h
  rw [Real.log_mul (ne_of_gt (mul_pos hd hp)) (ne_of_gt hq),Real.log_mul (ne_of_gt hd) (ne_of_gt hp)]
  unfold sigmoid complement softplus
  rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (by positivity),Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_exp]
  have he : Real.log (1+Real.exp x) = x + Real.log (1+Real.exp (-x)) := by
    have hx : Real.exp x * (1+Real.exp (-x)) = 1+Real.exp x := by
      rw [mul_add,mul_one,←Real.exp_add,add_neg_cancel,Real.exp_zero,add_comm]
    rw [← hx,Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity),Real.log_exp]
  linarith

end AxiomADResearch.StableBoundedTransform
