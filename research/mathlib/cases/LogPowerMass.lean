import ShapeMomentCalculus
import WeightedProbabilityIntegrals

namespace AxiomADResearch.LogPowerMass
open ShapeMomentCalculus WeightedProbabilityIntegrals BinaryRangeReduction StableRangeCertificates
open SignedIntervalCertificates ElementaryRangeCertificates Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 3000000

noncomputable def primitive (a x : ℝ) (k : ℕ) : ℝ :=
  if x = 0 then 0 else
  if k = 0 then x^a/a else
  if k = 1 then x^a*(Real.log x/a-1/a^2) else
  x^a*(Real.log x^2/a-2*Real.log x/a^2+2/a^3)

/-- The antiderivative is obtained by differentiating the actual integrated
    power mass in its exponent, not by assuming an endpoint limit. -/
theorem moment_zero_mass (a x : ℝ) (ha : 0 < a) (_hx : 0 ≤ x) :
    moment a x 0 (fun _ => 1) = primitive a x 0 := by
  have h := power_weight_integral a 0 x ha
  rw [Real.zero_rpow ha.ne',sub_zero] at h
  by_cases hz : x = 0
  · simp [moment,primitive,hz]
  · simpa [moment,momentIntegrand,primitive,hz] using h

theorem moment_one_mass (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    moment a x 1 (fun _ => 1) = primitive a x 1 := by
  by_cases hz : x = 0
  · simp [moment,primitive,hz]
  have hp := lt_of_le_of_ne hx (Ne.symm hz)
  have h := moment_shape_deriv a x 0 (fun _ => 1) ha hx continuousOn_const measurable_const
  have he : (fun s => primitive s x 0) =ᶠ[𝓝 a] (fun s => moment s x 0 (fun _ => 1)) := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    exact (moment_zero_mass s x hs hx).symm
  have hd := ((Real.hasStrictDerivAt_const_rpow hp a).hasDerivAt).div (hasDerivAt_id a) ha.ne'
  have hd' : HasDerivAt (fun s => primitive s x 0) (primitive a x 1) a := by
    convert hd using 1
    · funext s; simp [primitive,hz]
    · simp [primitive,hz,id_eq]; field_simp [ha.ne']
  exact h.unique (hd'.congr_of_eventuallyEq he.symm)

theorem moment_two_mass (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    moment a x 2 (fun _ => 1) = primitive a x 2 := by
  by_cases hz : x = 0
  · simp [moment,primitive,hz]
  have hp := lt_of_le_of_ne hx (Ne.symm hz)
  have h := moment_shape_deriv a x 1 (fun _ => 1) ha hx continuousOn_const measurable_const
  have he : (fun s => primitive s x 1) =ᶠ[𝓝 a] (fun s => moment s x 1 (fun _ => 1)) := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    exact (moment_one_mass s x hs hx).symm
  have h1 := (hasDerivAt_const a (Real.log x)).div (hasDerivAt_id a) ha.ne'
  have h2 := (hasDerivAt_const a (1:ℝ)).div ((hasDerivAt_id a).pow 2) (pow_ne_zero _ ha.ne')
  have hd := (Real.hasStrictDerivAt_const_rpow hp a).hasDerivAt.mul (h1.sub h2)
  have hd' : HasDerivAt (fun s => primitive s x 1) (primitive a x 2) a := by
    convert hd using 1
    · funext s; simp [primitive,hz]
    · simp [primitive,hz,id_eq]; field_simp [ha.ne']; ring
  exact h.unique (hd'.congr_of_eventuallyEq he.symm)

theorem log_weight_integrable (a l r : ℝ) (k : ℕ) (ha : 0 < a) (hl : 0 ≤ l) (hr : l ≤ r) :
    IntervalIntegrable (fun t : ℝ => t^(a-1)*Real.log t^k) volume l r := by
  have h := moment_integrable a r k (fun _ => 1) ha (hl.trans hr) continuousOn_const measurable_const
  have hi := h.mono_set (show uIcc l r ⊆ uIcc 0 r from by
    rw [uIcc_of_le hr,uIcc_of_le (hl.trans hr)]; exact Icc_subset_Icc_left hl)
  have he : momentIntegrand a k (fun _ => 1) = fun t : ℝ => t^(a-1)*Real.log t^k := by
    funext t; simp [momentIntegrand]
  rwa [he] at hi

theorem log_weight_integral (a l r : ℝ) (k : ℕ) (ha : 0 < a) (hl : 0 ≤ l) (hr : l ≤ r) (hk : k ≤ 2) :
    (∫ t in l..r, t^(a-1)*Real.log t^k) = primitive a r k-primitive a l k := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (log_weight_integrable a 0 l k ha le_rfl hl) (log_weight_integrable a l r k ha hl hr)
  have hm (x : ℝ) (hx : 0 ≤ x) : (∫ t in 0..x, t^(a-1)*Real.log t^k) = primitive a x k := by
    interval_cases k
    · simpa [moment,momentIntegrand] using moment_zero_mass a x ha hx
    · simpa [moment,momentIntegrand] using moment_one_mass a x ha hx
    · simpa [moment,momentIntegrand] using moment_two_mass a x ha hx
  rw [hm l hl,hm r (hl.trans hr)] at h
  linarith

/-- Exact rational enclosure of the analytic log-weighted antiderivative. -/
def primitiveFull (a x : ℚ) (k order : ℕ) : Option Bounds :=
  if 0 < a ∧ 0 ≤ x ∧ k ≤ 2 then
    if x = 0 then some ⟨0,0⟩ else do
      let p ← powFull x a order
      if k = 0 then pure (scale p (1/a)) else do
        let l ← logAuto x order
        let c := if k = 1 then shift (scale l (1/a)) (-1/a^2) else
          shift (add (scale (product l l) (1/a)) (scale l (-2/a^2))) (2/a^3)
        pure (product p c)
  else none

theorem primitive_full_sound (a x : ℚ) (k order : ℕ) (v : Bounds)
    (h : primitiveFull a x k order = some v) :
    0 < a ∧ 0 ≤ x ∧ k ≤ 2 ∧ v.encloses (primitive a x k) := by
  unfold primitiveFull at h
  split at h
  next hx =>
    refine ⟨hx.1,hx.2.1,hx.2.2,?_⟩
    by_cases hz : x = 0
    · simp [hz] at h; subst v; norm_num [primitive,Bounds.encloses,hz]
    · simp only [hz,ite_false] at h
      have hz' : (x:ℝ) ≠ 0 := by exact_mod_cast hz
      cases hp : powFull x a order <;> simp [hp] at h
      next p =>
        have he := (pow_full_sound _ _ _ _ hp).2
        by_cases hk : k = 0
        · simp [hk] at h; subst v
          have hh := scale_sound p (1/a) _ he
          push_cast at hh
          simpa [primitive,hz',hk,div_eq_mul_inv,mul_comm] using hh
        · simp only [hk,ite_false] at h
          cases hl : logAuto x order <;> simp [hl] at h
          next l =>
            have hf := (log_auto_sound _ _ _ hl).2
            by_cases hk1 : k = 1
            · simp [hk1] at h; subst v
              have hh := product_sound p (shift (scale l (1/a)) (-1/a^2)) _ _ he
                (shift_sound _ _ _ (scale_sound l (1/a) _ hf))
              push_cast at hh
              simpa [primitive,hz',hk1,div_eq_mul_inv,mul_comm,sub_eq_add_neg,neg_div] using hh
            · simp [hk1] at h; subst v
              have hh := product_sound p _ _ _ he (shift_sound _ (2/a^3) _
                (add_sound _ _ _ _ (scale_sound (product l l) (1/a) _ (product_sound l l _ _ hf hf))
                  (scale_sound l (-2/a^2) _ hf)))
              push_cast at hh
              have hh' : (x:ℝ)^((a:ℝ)) * ((1/(a:ℝ)) * (Real.log x*Real.log x) +
                  (-2/(a:ℝ)^2)*Real.log x + 2/(a:ℝ)^3) = primitive a x k := by
                simp only [primitive,hz',hk,hk1,ite_false]; ring
              rw [hh'] at hh
              simpa [one_div] using hh
  next _ => contradiction

def logMass (a l r : ℚ) (k order : ℕ) : Option Bounds :=
  if l ≤ r then do
    let lo ← primitiveFull a l k order
    let hi ← primitiveFull a r k order
    pure (add hi (neg lo))
  else none

theorem log_mass_sound (a l r : ℚ) (k order : ℕ) (v : Bounds) (h : logMass a l r k order = some v) :
    0 < a ∧ 0 ≤ l ∧ l ≤ r ∧ k ≤ 2 ∧ v.encloses (∫ t in (l:ℝ)..(r:ℝ), t^((a:ℝ)-1)*Real.log t^k) := by
  unfold logMass at h
  split at h
  next hr =>
    cases hl : primitiveFull a l k order <;> simp [hl] at h
    next lo =>
      cases hu : primitiveFull a r k order <;> simp [hu] at h
      next hi =>
        subst v
        obtain ⟨ha,hlo,hk,he⟩ := primitive_full_sound _ _ _ _ _ hl
        obtain ⟨_,_,_,hf⟩ := primitive_full_sound _ _ _ _ _ hu
        have hs := add_sound hi (neg lo) _ _ hf (neg_sound lo _ he)
        refine ⟨ha,hlo,hr,hk,?_⟩
        rw [log_weight_integral _ _ _ k (by exact_mod_cast ha) (by exact_mod_cast hlo) (by exact_mod_cast hr) hk]
        simpa only [sub_eq_add_neg] using hs
  next _ => contradiction

/-- A fixed-sign weight may be negative (e.g. log(t) for t<1). Unlike
    a nonnegative-weight quadrature rule, the interval endpoints reverse
    when the weight is negative. -/
theorem signed_weighted_product (w f : ℝ → ℝ) (l r : ℝ) (mass env : Bounds) (hr : l ≤ r)
    (hw : IntervalIntegrable w volume l r) (hf : ContinuousOn f (Icc l r))
    (hs : (∀ t ∈ Icc l r, 0 ≤ w t) ∨ (∀ t ∈ Icc l r, w t ≤ 0))
    (hb : ∀ t ∈ Icc l r, env.encloses (f t))
    (hm : mass.encloses (∫ t in l..r, w t)) :
    (product mass env).encloses (∫ t in l..r, w t*f t) := by
  have hwf := hw.mul_continuousOn (by rwa [uIcc_of_le hr]) (g := f)
  have he : (env.lo:ℝ) ≤ env.hi := (hb l ⟨le_rfl,hr⟩).1.trans (hb l ⟨le_rfl,hr⟩).2
  have hlo := product_sound mass env _ (env.lo:ℝ) hm ⟨le_rfl,he⟩
  have hhi := product_sound mass env _ (env.hi:ℝ) hm ⟨he,le_rfl⟩
  rcases hs with hp | hn
  · have hl : (env.lo:ℝ)*(∫ t in l..r, w t) ≤ ∫ t in l..r, w t*f t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hr (hw.const_mul _) hwf
      intro t ht; rw [mul_comm (env.lo:ℝ)]; exact mul_le_mul_of_nonneg_left (hb t ht).1 (hp t ht)
    have hu : (∫ t in l..r, w t*f t) ≤ (env.hi:ℝ)*(∫ t in l..r, w t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hr hwf (hw.const_mul _)
      intro t ht; rw [mul_comm (env.hi:ℝ)]; exact mul_le_mul_of_nonneg_left (hb t ht).2 (hp t ht)
    exact ⟨hlo.1.trans (by simpa only [mul_comm] using hl), (show (∫ t in l..r, w t*f t) ≤ _ from by simpa only [mul_comm] using hu).trans hhi.2⟩
  · have hl : (env.hi:ℝ)*(∫ t in l..r, w t) ≤ ∫ t in l..r, w t*f t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hr (hw.const_mul _) hwf
      intro t ht; rw [mul_comm (env.hi:ℝ)]; exact mul_le_mul_of_nonpos_left (hb t ht).2 (hn t ht)
    have hu : (∫ t in l..r, w t*f t) ≤ (env.lo:ℝ)*(∫ t in l..r, w t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hr hwf (hw.const_mul _)
      intro t ht; rw [mul_comm (env.lo:ℝ)]; exact mul_le_mul_of_nonpos_left (hb t ht).1 (hn t ht)
    exact ⟨hhi.1.trans (by simpa only [mul_comm] using hl), (show (∫ t in l..r, w t*f t) ≤ _ from by simpa only [mul_comm] using hu).trans hlo.2⟩

theorem log_weight_sign (a l r : ℝ) (k : ℕ) (hl : 0 ≤ l) (hk : k ≤ 2)
    (hside : k ≠ 1 ∨ r ≤ 1 ∨ 1 ≤ l) :
    (∀ t ∈ Icc l r, 0 ≤ t^(a-1)*Real.log t^k) ∨ (∀ t ∈ Icc l r, t^(a-1)*Real.log t^k ≤ 0) := by
  interval_cases k
  · left; intro t ht; simp; exact Real.rpow_nonneg (hl.trans ht.1) _
  · rcases hside with hn | hr | h1
    · contradiction
    · right; intro t ht; rw [pow_one]; exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hl.trans ht.1) _) (Real.log_nonpos (hl.trans ht.1) (ht.2.trans hr))
    · left; intro t ht; rw [pow_one]; exact mul_nonneg (Real.rpow_nonneg (hl.trans ht.1) _) (Real.log_nonneg (h1.trans ht.1))
  · left; intro t ht; exact mul_nonneg (Real.rpow_nonneg (hl.trans ht.1) _) (sq_nonneg _)

end AxiomADResearch.LogPowerMass
