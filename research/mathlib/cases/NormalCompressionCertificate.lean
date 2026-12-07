import NormalGlmGram
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace AxiomADResearch.NormalCompressionCertificate
open scoped BigOperators

/-- Coefficients of an exact residual polynomial. These are certificate
    data only: the production evaluator should use the factorized residual,
    never the cancellation-prone expanded polynomial. -/
structure Stats (p : Nat) where
  yy : ℝ
  xy : Fin p → ℝ
  gram : Fin p → Fin p → ℝ

noncomputable def stats (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (tail : ℝ) : Stats p :=
  ⟨tail^2 + ∑ i, (y i)^2, fun j => ∑ i, X i j * y i,
    fun j k => ∑ i, X i j * X i k⟩

noncomputable def rss (a : Stats p) (b : Fin p → ℝ) : ℝ :=
  a.yy - 2*(∑ j, b j*a.xy j) + ∑ j, ∑ k, b j*b k*a.gram j k

noncomputable def score (a : Stats p) (b : Fin p → ℝ) (j : Fin p) : ℝ :=
  a.xy j - ∑ k, a.gram j k*b k

/-- The extra constant tail covers the augmented QR residual without
    requiring an exact QR decomposition. The certificate compares the actual
    original and represented compressed residual polynomials. -/
theorem rss_correct (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) (tail : ℝ) :
    rss (stats X y tail) b = tail^2 + ∑ i, (y i - ∑ j, X i j*b j)^2 := by
  rw [normal_glm_gram_statistics Finset.univ Finset.univ X y b]
  simp only [rss, stats]
  ring

theorem score_correct (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) (tail : ℝ) (j : Fin p) :
    score (stats X y tail) b j = ∑ i, X i j * (y i - ∑ k, X i k*b k) := by
  simp only [score, stats, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Parameter-box bound for the difference between exact residual
    polynomials. The coefficients can be bounded once at fixed-data setup. -/
noncomputable def rssBudget (a q : Stats p) (B : Fin p → ℝ) : ℝ :=
  |a.yy-q.yy| + 2*(∑ j, B j*|a.xy j-q.xy j|) +
    ∑ j, ∑ k, B j*B k*|a.gram j k-q.gram j k|

noncomputable def scoreBudget (a q : Stats p) (B : Fin p → ℝ) (j : Fin p) : ℝ :=
  |a.xy j-q.xy j| + ∑ k, B k*|a.gram j k-q.gram j k|

private theorem abs_sum_bound {I : Type} [Fintype I] (v bound : I → ℝ)
    (h : ∀ i, |v i| ≤ bound i) : |∑ i, v i| ≤ ∑ i, bound i :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

theorem rss_error (a q : Stats p) (b B : Fin p → ℝ) (hB : ∀ j, |b j| ≤ B j) :
    |rss a b-rss q b| ≤ rssBudget a q B := by
  have hn (j : Fin p) : 0 ≤ B j := (abs_nonneg _).trans (hB j)
  have he : rss a b-rss q b =
      (a.yy-q.yy) - 2*(∑ j, b j*(a.xy j-q.xy j)) +
        ∑ j, ∑ k, b j*b k*(a.gram j k-q.gram j k) := by
    simp only [rss, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he]
  have hlin : |∑ j, b j*(a.xy j-q.xy j)| ≤ ∑ j, B j*|a.xy j-q.xy j| := by
    apply abs_sum_bound
    intro j
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB j) (abs_nonneg _)
  have hquad : |∑ j, ∑ k, b j*b k*(a.gram j k-q.gram j k)| ≤
      ∑ j, ∑ k, B j*B k*|a.gram j k-q.gram j k| := by
    apply abs_sum_bound
    intro j
    apply abs_sum_bound
    intro k
    rw [abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact mul_le_mul (hB j) (hB k) (abs_nonneg _) (hn j)
  calc
    _ ≤ |(a.yy-q.yy) - 2*(∑ j, b j*(a.xy j-q.xy j))| +
        |∑ j, ∑ k, b j*b k*(a.gram j k-q.gram j k)| := abs_add_le _ _
    _ ≤ (|a.yy-q.yy| + |2*(∑ j, b j*(a.xy j-q.xy j))|) +
        (∑ j, ∑ k, B j*B k*|a.gram j k-q.gram j k|) :=
      add_le_add (abs_sub _ _) hquad
    _ ≤ rssBudget a q B := by
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      unfold rssBudget
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlin (by norm_num : (0:ℝ) ≤ 2))) le_rfl

theorem score_error (a q : Stats p) (b B : Fin p → ℝ) (hB : ∀ j, |b j| ≤ B j) (j : Fin p) :
    |score a b j-score q b j| ≤ scoreBudget a q B j := by
  have he : score a b j-score q b j = (a.xy j-q.xy j) - ∑ k, (a.gram j k-q.gram j k)*b k := by
    simp only [score, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  unfold scoreBudget
  apply add_le_add le_rfl
  apply abs_sum_bound
  intro k
  rw [abs_mul, mul_comm (B k)]
  exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)

/-- Value, beta-gradient and log-sigma score error due to compression only.
    The fixed normalizer and N log(sigma) cancel exactly. No assumption of
    full rank. Evaluation rounding and certified coefficient construction
    are separate obligations. -/
noncomputable def logTarget (a : Stats p) (b : Fin p → ℝ) (s offset : ℝ) : ℝ :=
  -rss a b/(2*s^2)-offset

noncomputable def betaScore (a : Stats p) (b : Fin p → ℝ) (s : ℝ) (j : Fin p) : ℝ :=
  score a b j/s^2

noncomputable def logScaleScore (a : Stats p) (b : Fin p → ℝ) (s count : ℝ) : ℝ :=
  rss a b/s^2-count

theorem target_error (a q : Stats p) (b B : Fin p → ℝ) (hB : ∀ j, |b j| ≤ B j)
    (s offset : ℝ) (hs : 0 < s) :
    |logTarget a b s offset-logTarget q b s offset| ≤ rssBudget a q B/(2*s^2) := by
  have he : logTarget a b s offset-logTarget q b s offset = -(rss a b-rss q b)/(2*s^2) := by
    unfold logTarget
    ring
  rw [he, abs_div, abs_neg, abs_of_pos (show 0 < 2*s^2 by positivity)]
  exact div_le_div_of_nonneg_right (rss_error a q b B hB) (by positivity)

theorem beta_score_error (a q : Stats p) (b B : Fin p → ℝ) (hB : ∀ j, |b j| ≤ B j)
    (s : ℝ) (hs : 0 < s) (j : Fin p) :
    |betaScore a b s j-betaScore q b s j| ≤ scoreBudget a q B j/s^2 := by
  simp only [betaScore, ← sub_div, abs_div, abs_of_pos (show 0 < s^2 by positivity)]
  exact div_le_div_of_nonneg_right (score_error a q b B hB j) (by positivity)

theorem log_scale_score_error (a q : Stats p) (b B : Fin p → ℝ) (hB : ∀ j, |b j| ≤ B j)
    (s count : ℝ) (hs : 0 < s) :
    |logScaleScore a b s count-logScaleScore q b s count| ≤ rssBudget a q B/s^2 := by
  have he : logScaleScore a b s count-logScaleScore q b s count = (rss a b-rss q b)/s^2 := by
    unfold logScaleScore
    ring
  rw [he, abs_div, abs_of_pos (show 0 < s^2 by positivity)]
  exact div_le_div_of_nonneg_right (rss_error a q b B hB) (by positivity)

/-- The factorized residual scores are actual derivatives, not just algebraic
    surrogates. Allow any differentiable coefficient curve. -/
theorem rss_jvp (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (tail : ℝ)
    (b : Fin p → ℝ → ℝ) (db : Fin p → ℝ) (x : ℝ)
    (hb : ∀ j, HasDerivAt (b j) (db j) x) :
    HasDerivAt (fun t => rss (stats X y tail) (fun j => b j t))
      (-2 * ∑ j, score (stats X y tail) (fun j => b j x) j * db j) x := by
  have he : (fun t => rss (stats X y tail) (fun j => b j t)) =
      fun t => tail^2 + ∑ i, (y i - ∑ j, X i j*b j t)^2 := by
    funext t
    exact rss_correct X y _ tail
  rw [he]
  have hr (i : Fin n) : HasDerivAt (fun t => y i - ∑ j, X i j*b j t)
      (-(∑ j, X i j*db j)) x := by
    apply HasDerivAt.const_sub
    apply HasDerivAt.fun_sum
    intro j _
    exact (hb j).const_mul _
  have h : HasDerivAt (fun t => ∑ i, (y i - ∑ j, X i j*b j t)^2)
      (∑ i, 2*(y i - ∑ j, X i j*b j x)*(-(∑ j, X i j*db j))) x := by
    apply HasDerivAt.fun_sum
    intro i _
    apply ((hr i).pow 2).congr_deriv
    simp
  apply (h.const_add (tail^2)).congr_deriv
  simp only [score_correct, Finset.mul_sum, Finset.sum_mul, mul_neg]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The count is the original observation count, also after compression. -/
noncomputable def logSigmaTarget (a : Stats p) (b : Fin p → ℝ) (l count c : ℝ) : ℝ :=
  logTarget a b (Real.exp l) (count*l+c)

theorem log_sigma_target_jvp (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (tail : ℝ)
    (b : Fin p → ℝ → ℝ) (db : Fin p → ℝ) (l : ℝ → ℝ) (dl count c x : ℝ)
    (hb : ∀ j, HasDerivAt (b j) (db j) x) (hl : HasDerivAt l dl x) :
    let a := stats X y tail
    let bx := fun j => b j x
    let s := Real.exp (l x)
    HasDerivAt (fun t => logSigmaTarget a (fun j => b j t) (l t) count c)
      ((∑ j, betaScore a bx s j * db j) + logScaleScore a bx s count * dl) x := by
  have hs := hl.exp
  have hp := Real.exp_pos (l x)
  have hden := (hs.pow 2).const_mul (2 : ℝ)
  have hden' : (fun t => 2 * (Real.exp (l t))^2) x ≠ 0 := by positivity
  have h := (((rss_jvp X y tail b db x hb).neg.div hden hden').sub
    ((hl.const_mul count).add_const c))
  apply h.congr_deriv
  simp only [betaScore, logScaleScore, Pi.neg_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have he : (∑ j, score (stats X y tail) (fun j => b j x) j / Real.exp (l x)^2 * db j) =
      (∑ j, score (stats X y tail) (fun j => b j x) j * db j) / Real.exp (l x)^2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  field_simp [ne_of_gt hp]
  ring

end AxiomADResearch.NormalCompressionCertificate
