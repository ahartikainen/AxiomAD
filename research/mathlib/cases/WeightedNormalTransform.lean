import CompressionHvp
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch.WeightedNormalTransform
open scoped BigOperators
open NormalCompressionCertificate

/-- Fixed data scales and a fixed coefficient anchor. Normalization is done
once at preparation, not at every active parameter evaluation. -/
noncomputable def design (X : Fin n → Fin p → ℝ) (tau : Fin n → ℝ) : Fin n → Fin p → ℝ :=
  fun i j => X i j / tau i

noncomputable def response (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor : Fin p → ℝ) : Fin n → ℝ :=
  fun i => (y i - ∑ j, X i j * anchor j) / tau i

noncomputable def centered (b anchor : Fin p → ℝ) : Fin p → ℝ := fun j => b j - anchor j

noncomputable def cache (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor : Fin p → ℝ) : Stats p := stats (design X tau) (response X y tau anchor) 0

noncomputable def resid (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (b : Fin p → ℝ) (i : Fin n) : ℝ := y i - ∑ j, X i j * b j

/-- The anchor is arbitrary, not assumed to be the least-squares solution.
The identity also covers a rank-deficient or empty design. -/
theorem residual_correct (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor b : Fin p → ℝ) (i : Fin n) :
    response X y tau anchor i - ∑ j, design X tau i j * centered b anchor j =
      resid X y b i / tau i := by
  unfold response design centered resid
  simp only [div_eq_mul_inv]
  have he : (∑ j, X i j * (tau i)⁻¹ * (b j - anchor j)) =
      ((∑ j, X i j * b j) - ∑ j, X i j * anchor j) * (tau i)⁻¹ := by
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring

theorem rss_correct_weighted (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor b : Fin p → ℝ) :
    rss (cache X y tau anchor) (centered b anchor) = ∑ i, (resid X y b i / tau i)^2 := by
  unfold cache
  rw [rss_correct]
  simp only [zero_pow (by decide : (2 : Nat) ≠ 0), zero_add, residual_correct]

theorem score_correct_weighted (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor b : Fin p → ℝ) (j : Fin p) :
    score (cache X y tau anchor) (centered b anchor) j =
      ∑ i, (X i j * resid X y b i) / (tau i)^2 := by
  unfold cache
  rw [score_correct]
  apply Finset.sum_congr rfl
  intro i _
  rw [residual_correct]
  unfold design
  simp only [div_eq_mul_inv]
  ring

theorem gram_correct_weighted (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor : Fin p → ℝ) (j k : Fin p) :
    (cache X y tau anchor).gram j k = ∑ i, X i j * X i k / (tau i)^2 := by
  simp only [cache, stats, design]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv]
  ring

theorem rss_nonneg (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor b : Fin p → ℝ) : 0 ≤ rss (cache X y tau anchor) (centered b anchor) := by
  rw [rss_correct_weighted]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Fixed heterogeneous standard deviations tau_i times the active exp(l).
The data-dependent normalizer must be retained for normalized evaluation. -/
noncomputable def offset (tau : Fin n → ℝ) (c : ℝ) : ℝ := ∑ i, (Real.log (tau i) + c)

noncomputable def fullTarget (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (b : Fin p → ℝ) (l c : ℝ) : ℝ :=
  ∑ i, (-(resid X y b i / (tau i * Real.exp l))^2 / 2 - Real.log (tau i * Real.exp l) - c)

theorem target_correct (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor b : Fin p → ℝ) (l c : ℝ) (ht : ∀ i, 0 < tau i) :
    logSigmaTarget (cache X y tau anchor) (centered b anchor) l (n : ℝ) (offset tau c) =
      fullTarget X y tau b l c := by
  have hcount : (∑ _i : Fin n, l) = (n : ℝ) * l := by simp
  unfold logSigmaTarget logTarget fullTarget offset
  rw [rss_correct_weighted, ← hcount, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_mul (ne_of_gt (ht i)) (Real.exp_ne_zero l), Real.log_exp]
  field_simp [ne_of_gt (ht i), Real.exp_ne_zero l]
  ring

/-- Transfer the existing proved score/JVP contract to the heterogeneous
likelihood. The anchor and scales are fixed, not differentiated. -/
theorem target_jvp (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ) (anchor : Fin p → ℝ)
    (b : Fin p → ℝ → ℝ) (db : Fin p → ℝ) (l : ℝ → ℝ) (dl c x : ℝ)
    (ht : ∀ i, 0 < tau i) (hb : ∀ j, HasDerivAt (b j) (db j) x)
    (hl : HasDerivAt l dl x) :
    let a := cache X y tau anchor
    let bx := centered (fun j => b j x) anchor
    let s := Real.exp (l x)
    HasDerivAt (fun t => fullTarget X y tau (fun j => b j t) (l t) c)
      ((∑ j, betaScore a bx s j * db j) + logScaleScore a bx s (n : ℝ) * dl) x := by
  have he : (fun t => fullTarget X y tau (fun j => b j t) (l t) c) =
      fun t => logSigmaTarget (cache X y tau anchor) (centered (fun j => b j t) anchor)
        (l t) (n : ℝ) (offset tau c) := by
    funext t
    exact (target_correct X y tau anchor _ _ c ht).symm
  rw [he]
  exact log_sigma_target_jvp (design X tau) (response X y tau anchor) 0
    (fun j t => b j t - anchor j) db l dl (n : ℝ) (offset tau c) x
    (fun j => (hb j).sub_const _) hl

/-- Different choices of fixed anchors preserve the full target, for every
parameter value. This does not claim floating-point invariance. -/
theorem anchor_invariant (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (a a' b : Fin p → ℝ) (l c : ℝ) (ht : ∀ i, 0 < tau i) :
    logSigmaTarget (cache X y tau a) (centered b a) l (n : ℝ) (offset tau c) =
      logSigmaTarget (cache X y tau a') (centered b a') l (n : ℝ) (offset tau c) := by
  rw [target_correct X y tau a b l c ht, target_correct X y tau a' b l c ht]

/-- Uncompressed coefficient gradient and log-scale gradient. The
identity is independent of the anchor and holds as a function of parameters. -/
noncomputable def betaGradient (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (b : Fin p → ℝ) (l : ℝ) (j : Fin p) : ℝ :=
  (∑ i, X i j * resid X y b i / (tau i)^2) / Real.exp l ^ 2

noncomputable def logScaleGradient (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (b : Fin p → ℝ) (l : ℝ) : ℝ :=
  (∑ i, (resid X y b i / tau i)^2) / Real.exp l ^ 2 - (n : ℝ)

theorem beta_gradient_correct (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor b : Fin p → ℝ) (l : ℝ) (j : Fin p) :
    betaScore (cache X y tau anchor) (centered b anchor) (Real.exp l) j =
      betaGradient X y tau b l j := by
  unfold betaScore betaGradient
  rw [score_correct_weighted]

theorem log_scale_gradient_correct (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor b : Fin p → ℝ) (l : ℝ) :
    logScaleScore (cache X y tau anchor) (centered b anchor) (Real.exp l) (n : ℝ) =
      logScaleGradient X y tau b l := by
  unfold logScaleScore logScaleGradient
  rw [rss_correct_weighted]

/-- The derivative of the uncompressed weighted score is the cache HVP,
not merely an algebraic expression that resembles a second derivative. -/
theorem beta_hvp_correct (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor : Fin p → ℝ) (b : Fin p → ℝ → ℝ) (d : Fin p → ℝ) (l : ℝ → ℝ)
    (dl x : ℝ) (hb : ∀ j, HasDerivAt (b j) (d j) x) (hl : HasDerivAt l dl x)
    (j : Fin p) :
    HasDerivAt (fun t => betaGradient X y tau (fun k => b k t) (l t) j)
      (CompressionHvp.betaHvp (cache X y tau anchor) (centered (fun k => b k x) anchor)
        d (Real.exp (l x)) dl j) x := by
  have he : (fun t => betaGradient X y tau (fun k => b k t) (l t) j) =
      fun t => betaScore (cache X y tau anchor) (centered (fun k => b k t) anchor)
        (Real.exp (l t)) j := by
    funext t
    exact (beta_gradient_correct X y tau anchor _ _ j).symm
  rw [he]
  exact CompressionHvp.beta_hvp_derivative (cache X y tau anchor)
    (fun k t => b k t - anchor k) d l dl x (fun k => (hb k).sub_const _) hl j

theorem log_scale_hvp_correct (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor : Fin p → ℝ) (b : Fin p → ℝ → ℝ) (d : Fin p → ℝ) (l : ℝ → ℝ)
    (dl x : ℝ) (hb : ∀ j, HasDerivAt (b j) (d j) x) (hl : HasDerivAt l dl x) :
    HasDerivAt (fun t => logScaleGradient X y tau (fun k => b k t) (l t))
      (CompressionHvp.logScaleHvp (cache X y tau anchor) (centered (fun k => b k x) anchor)
        d (Real.exp (l x)) dl) x := by
  have he : (fun t => logScaleGradient X y tau (fun k => b k t) (l t)) =
      fun t => logScaleScore (cache X y tau anchor) (centered (fun k => b k t) anchor)
        (Real.exp (l t)) (n : ℝ) := by
    funext t
    exact (log_scale_gradient_correct X y tau anchor _ _).symm
  rw [he]
  exact CompressionHvp.log_scale_hvp_derivative (design X tau) (response X y tau anchor) 0
    (fun k t => b k t - anchor k) d l dl (n : ℝ) x (fun k => (hb k).sub_const _) hl

/-- Cache approximation errors are bounded on the *centered* coefficient
box. This covers errors in prepared scaled data and compression, not the
rounding of active parameter subtraction or subsequent evaluation. -/
theorem weighted_target_cache_error (X : Fin n → Fin p → ℝ) (y tau : Fin n → ℝ)
    (anchor b B : Fin p → ℝ) (q : Stats p) (l c : ℝ) (ht : ∀ i, 0 < tau i)
    (hB : ∀ j, |b j - anchor j| ≤ B j) :
    |fullTarget X y tau b l c -
      logSigmaTarget q (centered b anchor) l (n : ℝ) (offset tau c)| ≤
      rssBudget (cache X y tau anchor) q B / (2 * Real.exp l ^ 2) := by
  rw [← target_correct X y tau anchor b l c ht]
  exact target_error _ q _ B hB _ _ (Real.exp_pos l)

end AxiomADResearch.WeightedNormalTransform
