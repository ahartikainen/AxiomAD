import BulkOptimizationContracts
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum

namespace AxiomADResearch.LogitPolynomialContracts
open scoped BigOperators
open Finset BulkGlmContracts BulkOptimizationContracts StableBoundedTransform

/-! Exact-real polynomial truncation bounds. They are NOT floating-point
bounds for the machine coefficient encodings, range reduction, Horner
schedule or the native SIMD implementation. -/
noncomputable def expPoly (r : ℝ) : ℝ :=
  ∑ i ∈ range 14, r^i / (i.factorial : ℝ)

/-- The degree-13 polynomial on the reduced interval. -/
theorem exp_poly_bound (r : ℝ) (hr : |r| ≤ 35/100) :
    |Real.exp r - expPoly r| ≤ 1 / 10^16 := by
  have h := Real.exp_bound (x := r) (n := 14) (by linarith : |r| ≤ 1) (by decide)
  unfold expPoly
  norm_num [Nat.factorial] at h
  refine h.trans ?_
  have hpow : |r|^14 ≤ (35/100 : ℝ)^14 := pow_le_pow_left₀ (abs_nonneg _) hr _
  calc
    |r| ^ 14 * (1 / 81366405120 : ℝ) ≤
        (35/100 : ℝ)^14 * (1 / 81366405120 : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ 1 / 10^16 := by norm_num

/-- Exact range reduction identity for an arbitrary nonnegative exponent. -/
theorem exp_range_reduction (a : ℝ) (k : ℕ) :
    Real.exp (-a) = Real.exp ((k : ℝ)*Real.log 2-a) / 2^k := by
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have h : (2:ℝ)^k ≠ 0 := by positivity
  field_simp

noncomputable def logArg (q : ℝ) : ℝ := q/(2+q)
noncomputable def logPoly (q : ℝ) : ℝ :=
  2 * ∑ i ∈ range 16, (logArg q)^(2*i+1)/(2*i+1)

theorem log_arg_bounds (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ logArg q ∧ logArg q ≤ 1/3 := by
  unfold logArg
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 2+q)).2
    linarith

theorem log_arg_identity (q : ℝ) (h0 : 0 ≤ q) :
    (1+logArg q)/(1-logArg q) = 1+q := by
  unfold logArg
  have h : (2+q:ℝ) ≠ 0 := by positivity
  have h' : (1-q/(2+q):ℝ) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < 2+q)).2
    linarith
  field_simp
  ring

/-- The 16-term odd-power expansion underlying the native Horner form. -/
theorem log_poly_tail (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |Real.log (1+q)-logPoly q| ≤ 2*(logArg q)^33/(1-(logArg q)^2) := by
  have ht := log_arg_bounds q h0 h1
  have habs : |logArg q| < 1 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have h := Real.sum_range_sub_log_div_le habs 16
  rw [log_arg_identity q h0,abs_of_nonneg ht.1] at h
  unfold logPoly
  rw [show Real.log (1+q) - 2 * (∑ i ∈ range 16, logArg q ^ (2*i+1)/(2*i+1)) =
      2 * (1/2 * Real.log (1+q) - ∑ i ∈ range 16, logArg q ^ (2*i+1)/(2*i+1)) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  simpa only [Nat.reduceMul,Nat.reduceAdd,mul_div_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)

/-- Tail bound remains proportional to the small argument. -/
theorem log_poly_scaled_bound (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |Real.log (1+q)-logPoly q| ≤ (logArg q) / 10^14 := by
  have ht := log_arg_bounds q h0 h1
  have hsq : (logArg q)^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ ht.1 ht.2 _
  have hden : 0 < 1-(logArg q)^2 := by linarith
  refine (log_poly_tail q h0 h1).trans ?_
  apply (div_le_iff₀ hden).2
  have hp : (logArg q)^32 ≤ (1/3:ℝ)^32 := pow_le_pow_left₀ ht.1 ht.2 _
  have ha : 2*(logArg q)^32 ≤ (1-(logArg q)^2)/10^14 := by
    calc
      2*(logArg q)^32 ≤ 2*(1/3:ℝ)^32 := by linarith
      _ ≤ (1-(1/3:ℝ)^2)/10^14 := by norm_num
      _ ≤ (1-(logArg q)^2)/10^14 := by linarith
  have h := mul_le_mul_of_nonneg_right ha ht.1
  rw [show (logArg q)^33 = (logArg q)^32*logArg q by ring]
  nlinarith only [h]

/-- Arithmetic error from a substituted nonnegative exponential is not
amplified by either logistic score branch. -/
theorem small_score_lipschitz (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a/(1+a)-b/(1+b)| ≤ |a-b| := by
  have hd : 0 < (1+a)*(1+b) := by positivity
  have hge : 1 ≤ (1+a)*(1+b) := by nlinarith [mul_nonneg ha hb]
  rw [show a/(1+a)-b/(1+b) = (a-b)/((1+a)*(1+b)) by field_simp; ring,
    abs_div,abs_of_pos hd]
  exact (div_le_iff₀ hd).2 (by nlinarith [mul_nonneg (abs_nonneg (a-b)) (sub_nonneg.mpr hge)])

theorem large_score_lipschitz (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |1/(1+a)-1/(1+b)| ≤ |a-b| := by
  have h : 1/(1+a)-1/(1+b) = -(a/(1+a)-b/(1+b)) := by field_simp; ring
  rw [h,abs_neg]
  exact small_score_lipschitz a b ha hb

theorem curvature_lipschitz (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a/(1+a)^2-b/(1+b)^2| ≤ 2* |a-b| := by
  have h1 : |a/(1+a)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith)
  have h2 : |1/(1+b)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith)
  have he : a/(1+a)^2-b/(1+b)^2 =
      a/(1+a)*(1/(1+a)-1/(1+b)) + (a/(1+a)-b/(1+b))*(1/(1+b)) := by
    field_simp
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have h3 := large_score_lipschitz a b ha hb
  have h4 := small_score_lipschitz a b ha hb
  calc
    |a/(1+a)| * |1/(1+a)-1/(1+b)| + |a/(1+a)-b/(1+b)| * |1/(1+b)| ≤
      1* |a-b| + |a-b| * 1 := by gcongr
    _ = 2* |a-b| := by ring

/-! Grouped likelihood contracts: k is the sum of integer responses and n
is the group size. The real formulas also admit noninteger weights. -/
noncomputable def groupedBern (n k z : ℝ) : ℝ := k*z-n*softplus z
noncomputable def groupedScore (n k z : ℝ) : ℝ := k-n*sigmoid z
noncomputable def groupedCurvature (n z : ℝ) : ℝ := -n*(sigmoid z*complement z)

theorem bern_group_value {I : Type} (s : Finset I) (y : I → ℝ) (z : ℝ) :
    (∑ i ∈ s, bern (y i) z) = groupedBern s.card (∑ i ∈ s,y i) z := by
  simp [bern,groupedBern,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul]

theorem bern_group_score {I : Type} (s : Finset I) (y : I → ℝ) (z : ℝ) :
    (∑ i ∈ s, bernScore (y i) z) = groupedScore s.card (∑ i ∈ s,y i) z := by
  simp [bernScore,groupedScore,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]

theorem bern_group_deriv (n k z : ℝ) : HasDerivAt (groupedBern n k) (groupedScore n k z) z := by
  unfold groupedBern groupedScore
  simpa only [mul_one,id_eq] using ((hasDerivAt_id z).const_mul k).fun_sub ((softplus_derivative z).const_mul n)

theorem bern_group_second (n k z : ℝ) : HasDerivAt (groupedScore n k) (groupedCurvature n z) z := by
  unfold groupedScore groupedCurvature
  convert ((sigmoid_derivative z).const_mul n).const_sub k using 1
  ring

theorem bern_group_stable_value (n k z : ℝ) : groupedBern n k z =
    if 0 ≤ z then -n*Real.log (1+q z)-(n-k)*z else -n*Real.log (1+q z)+k*z := by
  by_cases h : 0 ≤ z
  · simp [groupedBern,h,q,abs_of_nonneg h,softplus_positive_branch]; ring
  · simp [groupedBern,h,q,abs_of_neg (lt_of_not_ge h),softplus]; ring

theorem bern_group_stable_score (n k z : ℝ) : groupedScore n k z =
    if 0 ≤ z then k*(q z*inv z)-(n-k)*inv z else k*inv z-(n-k)*(q z*inv z) := by
  have h1 := margin_score true z
  have h0 := margin_score false z
  have he : groupedScore n k z = k*bernScore 1 z + (n-k)*bernScore 0 z := by
    unfold groupedScore bernScore; ring
  rw [he,← show marginScore true z = bernScore 1 z by simpa using h1,
    ← show marginScore false z = bernScore 0 z by simpa using h0]
  rcases lt_trichotomy z 0 with h|h|h
  · simp [marginScore,margin,labelSign,h.not_ge,neg_nonneg.mpr h.le,q,inv,abs_of_neg h,abs_of_pos (neg_pos.mpr h)]; ring
  · subst z; simp [marginScore,margin,labelSign,q,inv]; ring
  · simp [marginScore,margin,labelSign,h.le,not_le.mpr (neg_neg_of_pos h),q,inv,abs_of_nonneg h.le,abs_of_neg (neg_neg_of_pos h)]; ring

theorem bern_group_stable_curvature (n z : ℝ) : groupedCurvature n z = -n*(q z*inv z)*inv z := by
  have h := margin_curvature true z
  simp [marginCurvature,margin,labelSign] at h
  unfold groupedCurvature
  nlinarith only [congrArg (fun x : ℝ => n*x) h]

noncomputable def groupedPoisson (n k z : ℝ) : ℝ := k*z-n*Real.exp z

theorem poisson_group_value {I : Type} (s : Finset I) (y : I → ℝ) (z : ℝ) :
    (∑ i ∈ s, poisson (y i) z) = groupedPoisson s.card (∑ i ∈ s,y i) z := by
  simp [poisson,groupedPoisson,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul]

theorem poisson_group_deriv (n k z : ℝ) :
    HasDerivAt (groupedPoisson n k) (k-n*Real.exp z) z := by
  unfold groupedPoisson
  simpa only [mul_one,id_eq] using ((hasDerivAt_id z).const_mul k).fun_sub ((Real.hasDerivAt_exp z).const_mul n)

theorem poisson_group_second (n k z : ℝ) : HasDerivAt (fun t => k-n*Real.exp t) (-n*Real.exp z) z := by
  convert ((Real.hasDerivAt_exp z).const_mul n).const_sub k using 1
  ring

/-- Native group totals fit exactly into a 53-bit binary64 significand. -/
theorem grouped_count_bound (n k : Nat) (hn : n ≤ 1000000) (hk : k ≤ n*2147483647) :
    k < 2^53 := by omega

end AxiomADResearch.LogitPolynomialContracts
