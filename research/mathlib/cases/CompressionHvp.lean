import NormalCompressionCertificate

namespace AxiomADResearch.CompressionHvp
open scoped BigOperators
open NormalCompressionCertificate

noncomputable def gramAction (a : Stats p) (d : Fin p → ℝ) (j : Fin p) : ℝ :=
  ∑ k, a.gram j k*d k

noncomputable def gramBudget (a q : Stats p) (D : Fin p → ℝ) (j : Fin p) : ℝ :=
  ∑ k, |a.gram j k-q.gram j k| *D k

/-- Error in a Hessian matrix-vector product's fixed Gram block. No rank or
    positive definiteness is needed for this comparison. -/
theorem gram_error (a q : Stats p) (d D : Fin p → ℝ) (hD : ∀ k, |d k| ≤ D k) (j : Fin p) :
    |gramAction a d j-gramAction q d j| ≤ gramBudget a q D j := by
  unfold gramAction gramBudget
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hD k) (abs_nonneg _)

/-- HVP in (beta, log sigma) coordinates. `d` is the direction in beta,
    `dl` the log-scale direction. -/
noncomputable def betaHvp (a : Stats p) (b d : Fin p → ℝ) (s dl : ℝ) (j : Fin p) : ℝ :=
  (-gramAction a d j-2*dl*score a b j)/s^2

noncomputable def logScaleHvp (a : Stats p) (b d : Fin p → ℝ) (s dl : ℝ) : ℝ :=
  (-2*(∑ j, score a b j*d j)-2*dl*rss a b)/s^2

theorem score_jvp (a : Stats p) (b : Fin p → ℝ → ℝ) (d : Fin p → ℝ) (t : ℝ)
    (h : ∀ j, HasDerivAt (b j) (d j) t) (j : Fin p) :
    HasDerivAt (fun x => score a (fun k => b k x) j) (-gramAction a d j) t := by
  unfold score gramAction
  apply HasDerivAt.const_sub
  apply HasDerivAt.fun_sum
  intro k _
  exact (h k).const_mul _

theorem beta_hvp_derivative (a : Stats p) (b : Fin p → ℝ → ℝ) (d : Fin p → ℝ)
    (l : ℝ → ℝ) (dl t : ℝ) (hb : ∀ k, HasDerivAt (b k) (d k) t)
    (hl : HasDerivAt l dl t) (j : Fin p) :
    HasDerivAt (fun x => betaScore a (fun k => b k x) (Real.exp (l x)) j)
      (betaHvp a (fun k => b k t) d (Real.exp (l t)) dl j) t := by
  have he : (fun x => (Real.exp (l x))^2) t ≠ 0 := by positivity
  apply ((score_jvp a b d t hb j).div (hl.exp.pow 2) he).congr_deriv
  simp only [betaHvp,Nat.reduceSub,pow_one,Pi.pow_apply]
  field_simp [ne_of_gt (Real.exp_pos (l t))]
  ring

theorem log_scale_hvp_derivative (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (tail : ℝ)
    (b : Fin p → ℝ → ℝ) (d : Fin p → ℝ) (l : ℝ → ℝ) (dl count t : ℝ)
    (hb : ∀ j, HasDerivAt (b j) (d j) t) (hl : HasDerivAt l dl t) :
    let a := stats X y tail
    HasDerivAt (fun x => logScaleScore a (fun k => b k x) (Real.exp (l x)) count)
      (logScaleHvp a (fun k => b k t) d (Real.exp (l t)) dl) t := by
  dsimp only
  have he : (fun x => (Real.exp (l x))^2) t ≠ 0 := by positivity
  apply (((rss_jvp X y tail b d t hb).div (hl.exp.pow 2) he).sub_const count).congr_deriv
  simp only [logScaleHvp,Nat.reduceSub,pow_one,Pi.pow_apply]
  field_simp [ne_of_gt (Real.exp_pos (l t))]
  ring

theorem beta_hvp_error (a q : Stats p) (b B d D : Fin p → ℝ)
    (hB : ∀ j, |b j| ≤ B j) (hD : ∀ j, |d j| ≤ D j)
    (s dl : ℝ) (hs : 0 < s) (j : Fin p) :
    |betaHvp a b d s dl j-betaHvp q b d s dl j| ≤
      (gramBudget a q D j+2*|dl| *scoreBudget a q B j)/s^2 := by
  have he : betaHvp a b d s dl j-betaHvp q b d s dl j =
      (-(gramAction a d j-gramAction q d j)-2*dl*(score a b j-score q b j))/s^2 := by
    unfold betaHvp
    ring
  rw [he,abs_div,abs_of_pos (show 0 < s^2 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact add_le_add (gram_error a q d D hD j)
    (mul_le_mul_of_nonneg_left (score_error a q b B hB j) (by positivity))

theorem log_scale_hvp_error (a q : Stats p) (b B d D : Fin p → ℝ)
    (hB : ∀ j, |b j| ≤ B j) (hD : ∀ j, |d j| ≤ D j)
    (s dl : ℝ) (hs : 0 < s) :
    |logScaleHvp a b d s dl-logScaleHvp q b d s dl| ≤
      (2*(∑ j, scoreBudget a q B j*D j)+2*|dl| *rssBudget a q B)/s^2 := by
  have hsum : |∑ j, (score a b j-score q b j)*d j| ≤ ∑ j, scoreBudget a q B j*D j := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul (score_error a q b B hB j) (hD j) (abs_nonneg _)
      ((abs_nonneg _).trans (score_error a q b B hB j))
  have he : logScaleHvp a b d s dl-logScaleHvp q b d s dl =
      (-2*(∑ j, (score a b j-score q b j)*d j)-2*dl*(rss a b-rss q b))/s^2 := by
    simp only [logScaleHvp,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [he,abs_div,abs_of_pos (show 0 < s^2 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0),neg_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num))
    (mul_le_mul_of_nonneg_left (rss_error a q b B hB) (by positivity))

end AxiomADResearch.CompressionHvp
