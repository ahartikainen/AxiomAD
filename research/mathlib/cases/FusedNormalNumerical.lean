import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace AxiomADResearch.FusedNormalNumerical
open scoped BigOperators

/-- A local product contract at the actually reported operands. There is no
assumption about the rounding of reals that are never evaluated. -/
theorem product_error (a b ah bh out ea eb : ℝ)
    (ha : |ah-a| ≤ ea) (hb : |bh-b| ≤ eb) :
    |out-a*b| ≤ |out-ah*bh| + |ah| * eb + ea * |b| := by
  calc
    _ ≤ |out-ah*bh| + |ah*bh-a*b| := abs_sub_le _ _ _
    _ ≤ |out-ah*bh| + (|ah| * eb + ea * |b|) := by
      apply add_le_add le_rfl
      rw [show ah*bh-a*b = ah*(bh-b)+(ah-a)*b by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    _ = _ := by ring

/-- The same contract using only the reported operand and its error bound,
when an exact operand is unavailable to the certificate evaluator. -/
theorem product_error_reported (a b ah bh out ea eb : ℝ)
    (ha : |ah-a| ≤ ea) (hb : |bh-b| ≤ eb) :
    |out-a*b| ≤ |out-ah*bh| + |ah| * eb + ea*(|bh| + eb) := by
  have hmag : |b| ≤ |bh| + eb := by
    calc
      |b| = |bh+(b-bh)| := by congr 1; ring
      _ ≤ |bh| + |b-bh| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm b bh]; exact add_le_add le_rfl hb
  apply (product_error a b ah bh out ea eb ha hb).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmag ((abs_nonneg _).trans ha))

/-- Squaring a reported standardized residual. This exploits that both
operands of the square are the same uncertain quantity. -/
theorem square_error (z zh q e : ℝ) (hz : |zh-z| ≤ e) :
    |q-z^2| ≤ |q-zh^2| + e*(2 * |zh| + e) := by
  rw [pow_two z, pow_two zh]
  calc
    _ ≤ |q-zh*zh| + |zh| * e + e*(|zh| + e) :=
      product_error_reported z z zh zh q e e hz hz
    _ = _ := by ring

/-- Direct division is the fallback when the native cached reciprocal
cannot be represented safely. Scale is exact and strictly positive. -/
theorem direct_division_error (r rh s z e : ℝ) (hs : 0 < s) (hr : |rh-r| ≤ e) :
    |z-r/s| ≤ |z-rh/s| + e/s := by
  apply (abs_sub_le z (rh/s) (r/s)).trans
  apply add_le_add le_rfl
  rw [← sub_div, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hr hs.le

/-- A captured lane of the shared-scale fast path. All represented values
must have been decoded as finite numbers before applying this theorem. -/
structure Lane where
  residual : ℝ
  standardized : ℝ
  square : ℝ
  meanScore : ℝ

noncomputable def residualBudget (a : Lane) (y m : ℝ) : ℝ := |a.residual-(y-m)|

noncomputable def standardizedBudget (a : Lane) (y m s u : ℝ) : ℝ :=
  |a.standardized-a.residual*u| + |a.residual| * |u-s⁻¹| + residualBudget a y m * |s⁻¹|

noncomputable def squareBudget (a : Lane) (y m s u : ℝ) : ℝ :=
  |a.square-a.standardized^2| + standardizedBudget a y m s u*(2 * |a.standardized| +
    standardizedBudget a y m s u)

noncomputable def meanBudget (a : Lane) (y m s u : ℝ) : ℝ :=
  |a.meanScore-a.standardized*u| + |a.standardized| * |u-s⁻¹| +
    standardizedBudget a y m s u * |s⁻¹|

/-- The native schedule uses r*u, with u a reused reported reciprocal.
The error budget is calculated from this trace rather than a global oracle. -/
theorem standardized_sound (a : Lane) (y m s u : ℝ) :
    |a.standardized-(y-m)/s| ≤ standardizedBudget a y m s u := by
  rw [div_eq_mul_inv]
  exact product_error (y-m) s⁻¹ a.residual u a.standardized _ _ le_rfl le_rfl

theorem square_sound (a : Lane) (y m s u : ℝ) :
    |a.square-((y-m)/s)^2| ≤ squareBudget a y m s u :=
  square_error _ _ _ _ (standardized_sound a y m s u)

theorem mean_sound (a : Lane) (y m s u : ℝ) :
    |a.meanScore-(y-m)/s^2| ≤ meanBudget a y m s u := by
  have he : (y-m)/s^2 = ((y-m)/s)*s⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  exact product_error _ _ _ _ _ _ _ (standardized_sound a y m s u) le_rfl

theorem observation_sound (a : Lane) (y m s u : ℝ) :
    |(-a.meanScore) - (-(y-m)/s^2)| ≤ meanBudget a y m s u := by
  rw [show -a.meanScore - (-(y-m)/s^2) = -(a.meanScore - (y-m)/s^2) by ring, abs_neg]
  exact mean_sound a y m s u

/-- All lanes retain their own error budgets. The extra local term accounts
for the actual sum-of-squares reduction, including a changed SIMD schedule. -/
theorem sum_error {I : Type} [Fintype I] (v vh e : I → ℝ) (out : ℝ)
    (h : ∀ i, |vh i-v i| ≤ e i) :
    |out-(∑ i, v i)| ≤ |out-(∑ i, vh i)| + ∑ i, e i := by
  apply (abs_sub_le out (∑ i, vh i) (∑ i, v i)).trans
  apply add_le_add le_rfl
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

theorem sum_squares_sound (a : Fin n → Lane) (y m : Fin n → ℝ) (s u out : ℝ) :
    |out-(∑ i, ((y i-m i)/s)^2)| ≤ |out-(∑ i, (a i).square)| +
      ∑ i, squareBudget (a i) (y i) (m i) s u :=
  sum_error _ _ _ _ (fun i => square_sound (a i) (y i) (m i) s u)

theorem broadcast_mean_sound (a : Fin n → Lane) (y m : Fin n → ℝ) (s u out : ℝ) :
    |out-(∑ i, (y i-m i)/s^2)| ≤ |out-(∑ i, (a i).meanScore)| +
      ∑ i, meanBudget (a i) (y i) (m i) s u :=
  sum_error _ _ _ _ (fun i => mean_sound (a i) (y i) (m i) s u)

/-- Bound the final target, separately retaining errors in the logarithmic
normalizer and the constant. `logs` may be a certified transcendental result;
this theorem does not assert a libm error bound. -/
theorem target_error (q qh logs logh c ch out eq el ec : ℝ)
    (hq : |qh-q| ≤ eq) (hl : |logh-logs| ≤ el) (hc : |ch-c| ≤ ec) :
    |out-(-q/2-logs-c)| ≤ |out-(-qh/2-logh-ch)| + eq/2 + el + ec := by
  have he : |(-qh/2-logh-ch)-(-q/2-logs-c)| ≤ eq/2+el+ec := by
    rw [show (-qh/2-logh-ch)-(-q/2-logs-c) = -(qh-q)/2-(logh-logs)-(ch-c) by ring]
    apply (abs_sub _ _).trans
    apply add_le_add _ hc
    apply (abs_sub _ _).trans
    rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact add_le_add (div_le_div_of_nonneg_right hq (by norm_num)) hl
  linarith only [abs_sub_le out (-qh/2-logh-ch) (-q/2-logs-c), he]

/-- Shared-scale score after reducing all squares. The original observation
count is represented explicitly, so a rounded integer-to-f64 conversion
cannot silently disappear from the numerical contract. -/
theorem scale_score_error (q qh count counth k s out eq en : ℝ)
    (hs : 0 < s) (hq : |qh-q| ≤ eq) (hn : |counth-count| ≤ en) :
    |out-(q-k*count)/s| ≤ |out-(qh-k*counth)/s| + (eq+|k| * en)/s := by
  apply (abs_sub_le out ((qh-k*counth)/s) ((q-k*count)/s)).trans
  apply add_le_add le_rfl
  rw [← sub_div, abs_div, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [show (qh-k*counth)-(q-k*count) = (qh-q)-k*(counth-count) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add hq (mul_le_mul_of_nonneg_left hn (abs_nonneg _))

/-- End-to-end shared-scale target error for the captured arithmetic lanes.
Only the logarithm and normalizer errors remain separate input contracts. -/
theorem shared_target_sound (a : Fin n → Lane) (y m : Fin n → ℝ)
    (s u qh logs logh c ch out el ec : ℝ)
    (hl : |logh-logs| ≤ el) (hc : |ch-c| ≤ ec) :
    |out-(-(∑ i, ((y i-m i)/s)^2)/2-logs-c)| ≤
      |out-(-qh/2-logh-ch)| +
        (|qh-(∑ i, (a i).square)| + ∑ i, squareBudget (a i) (y i) (m i) s u)/2 + el + ec :=
  target_error _ _ _ _ _ _ _ _ _ _ (sum_squares_sound a y m s u qh) hl hc

/-- End-to-end shared-scale derivative error, including the reported count. -/
theorem shared_scale_sound (a : Fin n → Lane) (y m : Fin n → ℝ)
    (s u qh counth k out en : ℝ) (hs : 0 < s) (hn : |counth-(n : ℝ)| ≤ en) :
    |out-((∑ i, ((y i-m i)/s)^2)-k*(n : ℝ))/s| ≤
      |out-(qh-k*counth)/s| +
        (|qh-(∑ i, (a i).square)| + (∑ i, squareBudget (a i) (y i) (m i) s u) + |k| * en)/s :=
  scale_score_error _ _ _ _ _ _ _ _ _ hs (sum_squares_sound a y m s u qh) hn

end AxiomADResearch.FusedNormalNumerical
