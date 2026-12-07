module
public import RationalRootPowers
public import BetaInverseReference
public import AdaptiveInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace AxiomADResearch.BetaAdaptiveReference
open RationalQuadrature IntervalConvergence RationalRootPowers AdaptiveGrid BetaInverseReference
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1500000

/-- The substitution t=x*s^(1/a) cancels t^(a-1) against the Jacobian.
    Clamp the auxiliary argument to [0,1] to get a continuous global
    extension, without altering the integral on that interval. -/
noncomputable def kernel (a b x s : ℝ) : ℝ :=
  (max (1-x) (1-x*(min 1 (max 0 s))^(1/a)))^(b-1)

theorem kernel_continuous (a b x : ℝ) (ha : 0 < a) (hx : x < 1) : Continuous (kernel a b x) := by
  unfold kernel
  apply Continuous.rpow_const
  · apply continuous_const.max
    apply continuous_const.sub
    apply continuous_const.mul
    exact (continuous_const.min (continuous_const.max continuous_id)).rpow_const (fun _ => Or.inr (by positivity))
  · intro s
    exact Or.inl (ne_of_gt (lt_of_lt_of_le (by linarith : 0 < 1-x) (le_max_left _ _)))

theorem kernel_on_unit (a b x s : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hs : s ∈ Icc (0:ℝ) 1) :
    kernel a b x s = (1-x*s^(1/a))^(b-1) := by
  unfold kernel
  rw [max_eq_right hs.1,min_eq_right hs.2,max_eq_right]
  have h := Real.rpow_le_rpow hs.1 hs.2 (by positivity : 0 ≤ 1/a)
  rw [Real.one_rpow] at h
  linarith [mul_le_mul_of_nonneg_left h hx]

theorem substitution_integrand (a b x s : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    betaDensity a b (x*s^(1/a)) * (x*((1/a)*s^(1/a-1))) = (x^a/a)*kernel a b x s := by
  rw [kernel_on_unit a b x s ha hx.le ⟨hs.1.le,hs.2⟩]
  unfold betaDensity
  rw [Real.mul_rpow hx.le (Real.rpow_nonneg hs.1.le _),← Real.rpow_mul hs.1.le]
  have hxp : x^(a-1)*x = x^a := by
    calc
      _ = x^(a-1)*x^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx,sub_add_cancel]
  have hsp : s^((1/a)*(a-1))*s^(1/a-1) = 1 := by
    rw [← Real.rpow_add hs.1]
    rw [show 1/a*(a-1)+(1/a-1) = 0 by field_simp [ha.ne']; ring,Real.rpow_zero]
  calc
    _ = (x^(a-1)*x)*(s^((1/a)*(a-1))*s^(1/a-1))*(1-x*s^(1/a))^(b-1)/a := by ring
    _ = _ := by rw [hxp,hsp]; ring

theorem beta_mass_substitution (a b x : ℝ) (ha : 0 < a) (hx : 0 < x) (_h1 : x < 1) :
    (∫ t in (0:ℝ)..x, betaDensity a b t) = (x^a/a)*(∫ s in (0:ℝ)..1, kernel a b x s) := by
  have hc : Continuous (fun s : ℝ => x*s^(1/a)) := continuous_const.mul (Real.continuous_rpow_const (by positivity))
  have hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s : ℝ => x*s^(1/a)) (x*((1/a)*s^(1/a-1))) s := by
    intro s hs
    exact (Real.hasDerivAt_rpow_const (p := 1/a) (Or.inl hs.1.ne')).const_mul x
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1) (f := fun s : ℝ => x*s^(1/a))
    (f' := fun s : ℝ => x*((1/a)*s^(1/a-1))) (g := betaDensity a b)
    hc.continuousOn (by simpa using hd) (by intro s hs; simp only [min_eq_left (by norm_num : (0:ℝ) ≤ 1),max_eq_right (by norm_num : (0:ℝ) ≤ 1)] at hs; exact mul_nonneg hx.le (mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _)))
  rw [Real.zero_rpow (by positivity : (1/a:ℝ) ≠ 0),mul_zero,Real.one_rpow,mul_one] at hsub
  rw [← hsub,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  exact Eventually.of_forall fun s hs => by
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
    exact substitution_integrand a b x s ha hx hs

def kernelBox (a b x : ℚ) (n : ℕ) (s : Interval) : Interval :=
  signedPower (b-1) (1-x)
    (plus (point 1) (neg (scale x (powMagnitude (1/a) (clipUnit s) n)))) n

theorem kernel_box_sound (a b x : ℚ) (n : ℕ) (s : Interval) (t : ℝ)
    (ha : 0 < a) (h1 : x < 1) (hs : Encloses s t) :
    Encloses (kernelBox a b x n s) (kernel a b x t) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hclip := clip_unit_sound s t hs
  have hp := pow_magnitude_sound (1/a) _ n _ hclip
  rw [max_eq_right (by positivity : 0 ≤ min 1 (max 0 t))] at hp
  push_cast at hp
  rw [abs_of_pos (by positivity : (0:ℝ) < 1/a)] at hp
  have h := signed_power_sound (b-1) (1-x) _ n _ (by linarith) (plus_sound _ _ _ _ (point_sound 1)
    (neg_sound _ _ (scale_sound x _ _ hp)))
  push_cast at h
  simpa only [kernelBox,kernel,sub_eq_add_neg] using h

theorem kernel_box_consistent (a b x : ℚ) (ha : 0 < a) (h1 : x < 1) :
    Consistent (kernelBox a b x) (kernel a b x) := by
  intro ns bs t hn ht
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hclip := clip_unit_tight atTop bs t ht
  have hp := pow_magnitude_tight atTop (1/a) _ ns _ hclip hn
  rw [max_eq_right (by positivity : 0 ≤ min 1 (max 0 t))] at hp
  push_cast at hp
  rw [abs_of_pos (by positivity : (0:ℝ) < 1/a)] at hp
  have h := signed_power_tight atTop (b-1) (1-x) _ ns _ (by linarith)
    (plus_tight atTop _ _ _ _ (const_tight atTop 1) (neg_tight atTop _ _ (scale_tight atTop x _ _ hp))) hn
  push_cast at h
  simpa only [kernelBox,kernel,sub_eq_add_neg] using h

def massBox (a b x : ℚ) (n : ℕ) : Interval :=
  product (scale (1/a) (powMagnitude a (point x) n)) (grid n (kernelBox a b x n))

theorem mass_box_sound (a b x : ℚ) (n : ℕ) (ha : 0 < a) (hx : 0 < x) (h1 : x < 1) :
    Encloses (massBox a b x n) (∫ t in (0:ℝ)..(x:ℝ), betaDensity a b t) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have h1' : (x:ℝ) < 1 := by exact_mod_cast h1
  have hp := pow_magnitude_sound a (point x) n x (point_sound x)
  rw [max_eq_right hx'.le,abs_of_pos ha'] at hp
  have hg := grid_sound n (kernelBox a b x n) (kernel a b x) (kernel_continuous _ _ _ ha' h1')
    (fun s t hs => kernel_box_sound a b x n s t ha h1 hs)
  have h := product_sound _ _ _ _ (scale_sound (1/a) _ _ hp) hg
  rw [beta_mass_substitution _ _ _ ha' hx' h1']
  simpa [massBox,Rat.cast_div,div_eq_mul_inv,mul_comm,mul_left_comm] using h

theorem mass_box_tight (a b x : ℚ) (ha : 0 < a) (hx : 0 < x) (h1 : x < 1) :
    Tight atTop (massBox a b x) (∫ t in (0:ℝ)..(x:ℝ), betaDensity a b t) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have h1' : (x:ℝ) < 1 := by exact_mod_cast h1
  have hp := pow_magnitude_tight atTop a _ id _ (const_tight atTop x) tendsto_id
  rw [max_eq_right hx'.le,abs_of_pos ha'] at hp
  have hg := grid_tight (kernelBox a b x) (kernel a b x) (kernel_box_consistent a b x ha h1)
    (fun n s t hs => kernel_box_sound a b x n s t ha h1 hs) (kernel_continuous _ _ _ ha' h1')
  have h := product_tight atTop _ _ _ _ (scale_tight atTop (1/a) _ _ hp) hg
  rw [beta_mass_substitution _ _ _ ha' hx' h1']
  convert h using 1
  · rfl
  · push_cast
    ring

/-- Split the normalizing integral at 1/2 and reflect the second half.
    Both singular endpoints are removed independently by the same
    substitution, so no approximation to Gamma is needed here. -/
theorem norm_split (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    betaNorm a b = (∫ t in (0:ℝ)..1/2, betaDensity a b t) + (∫ t in (0:ℝ)..1/2, betaDensity b a t) := by
  have h := beta_reflection a b (1/2) ha hb (by norm_num) (by norm_num)
  have he : betaNorm b a = betaNorm a b := by unfold betaNorm; rw [mul_comm,add_comm b a]
  rw [show (1:ℝ)-1/2=1/2 by ring] at h
  unfold betaI at h
  rw [he,← add_div] at h
  have hn := (beta_norm_pos a b ha hb).ne'
  symm
  simpa only [one_mul] using (div_eq_iff hn).mp h

def normBox (a b : ℚ) (n : ℕ) : Interval := plus (massBox a b (1/2) n) (massBox b a (1/2) n)

theorem norm_box_sound (a b : ℚ) (n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Encloses (normBox a b n) (betaNorm a b) := by
  rw [norm_split _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  have h := plus_sound _ _ _ _ (mass_box_sound a b (1/2) n ha (by norm_num) (by norm_num))
    (mass_box_sound b a (1/2) n hb (by norm_num) (by norm_num))
  norm_num at h ⊢
  exact h

theorem norm_box_tight (a b : ℚ) (ha : 0 < a) (hb : 0 < b) : Tight atTop (normBox a b) (betaNorm a b) := by
  rw [norm_split _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  have h := plus_tight atTop _ _ _ _ (mass_box_tight a b (1/2) ha (by norm_num) (by norm_num))
    (mass_box_tight b a (1/2) hb (by norm_num) (by norm_num))
  norm_num at h ⊢
  exact h

/-- Concrete convergent CDF evaluator, with exact endpoints. -/
def cdfBox (a b x : ℚ) (n : ℕ) : Option Interval :=
  if 0 < a ∧ 0 < b ∧ 0 ≤ x ∧ x ≤ 1 then
    if x = 0 then some (point 0) else if x = 1 then some (point 1) else do
      let r ← inv (normBox a b n)
      pure (product (massBox a b x n) r)
  else none

theorem cdf_box_sound (a b x : ℚ) (n : ℕ) (v : Interval) (h : cdfBox a b x n = some v) :
    0 < a ∧ 0 < b ∧ 0 ≤ x ∧ x ≤ 1 ∧ Encloses v (betaI a b x) := by
  unfold cdfBox at h
  split at h
  next hx =>
    refine ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,?_⟩
    split at h
    next h0 =>
      cases h
      rw [h0,Rat.cast_zero,beta_i_zero]
      simpa using point_sound 0
    next h0 =>
      split at h
      next h1 =>
        cases h
        rw [h1,Rat.cast_one,beta_i_one _ _ (by exact_mod_cast hx.1) (by exact_mod_cast hx.2.1)]
        simpa using point_sound 1
      next h1 =>
        obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        have he := (inv_sound _ _ _ (norm_box_sound a b n hx.1 hx.2.1) hr).2
        have hm := mass_box_sound a b x n hx.1 (lt_of_le_of_ne hx.2.2.1 (Ne.symm h0)) (lt_of_le_of_ne hx.2.2.2 h1)
        simpa only [betaI,div_eq_mul_inv,one_div,one_mul] using product_sound _ _ _ _ hm he
  next _ => contradiction

def cdfCandidate (a b x : ℚ) (n : ℕ) : Interval :=
  product (massBox a b x n) (positiveInv (normBox a b n))

theorem cdf_candidate_tight (a b x : ℚ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    Tight atTop (cdfCandidate a b x) (betaI a b x) := by
  have hn := norm_box_tight a b ha hb
  have hp := beta_norm_pos (a:ℝ) b (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hm := mass_box_tight a b x ha hx h1
  unfold cdfCandidate
  simpa only [betaI,div_eq_mul_inv,one_div,one_mul] using
    product_tight atTop _ _ _ _ hm (positive_inv_tight atTop _ _ hn hp)

theorem cdf_candidate_eventually (a b x : ℚ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    ∀ᶠ n in atTop, cdfBox a b x n = some (cdfCandidate a b x n) := by
  have hn := norm_box_tight a b ha hb
  have hp := beta_norm_pos (a:ℝ) b (by exact_mod_cast ha) (by exact_mod_cast hb)
  filter_upwards [eventual_positive atTop _ _ hn hp] with n hn'
  simp [cdfBox,cdfCandidate,ha,hb,hx.le,h1.le,hx.ne',h1.ne,inv,hn',positiveInv]

def compare (a b p q : ℚ) (n : ℕ) : Option Bool :=
  if q ≤ 0 then some true else if 1 ≤ q then some false else do
    let v ← cdfBox a b q n
    if v.hi < p then some true else if p < v.lo then some false else none

theorem compare_sound (a b p : ℚ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    AdaptiveInverse.SoundCompare (compare a b p) (quantile a b p) := by
  obtain ⟨hz,hzp⟩ := quantile_spec (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)
  intro q n s h
  unfold compare at h
  split at h
  next hq =>
    cases h
    exact (show (q:ℝ) ≤ 0 from by exact_mod_cast hq).trans hz.1.le
  next hq =>
    split at h
    next hq1 =>
      cases h
      exact hz.2.le.trans (show (1:ℝ) ≤ q from by exact_mod_cast hq1)
    next hq1 =>
      obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
      have he := (cdf_box_sound _ _ _ _ _ hv).2.2.2.2
      have hm := beta_strict_mono (a:ℝ) b (by exact_mod_cast ha) (by exact_mod_cast hb)
      have hq' : (q:ℝ) ∈ Icc 0 1 := ⟨by exact_mod_cast le_of_lt (lt_of_not_ge hq),by exact_mod_cast le_of_lt (lt_of_not_ge hq1)⟩
      have hz' : quantile a b p ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
      split at h
      next hlt =>
        cases h
        change (q:ℝ) ≤ quantile a b p
        by_contra! hbad
        have hbad' := hm hz' hq' hbad
        rw [hzp] at hbad'
        have hlt' : (v.hi:ℝ) < p := by exact_mod_cast hlt
        linarith [he.2]
      next _ =>
        split at h
        next hlt =>
          cases h
          change quantile a b p ≤ (q:ℝ)
          by_contra! hbad
          have hbad' := hm hq' hz' hbad
          rw [hzp] at hbad'
          have hlt' : (p:ℝ) < v.lo := by exact_mod_cast hlt
          linarith [he.1]
        next _ => contradiction

theorem compare_decides (a b p : ℚ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    AdaptiveInverse.DecidesAway (compare a b p) (quantile a b p) := by
  obtain ⟨hz,hzp⟩ := quantile_spec (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)
  intro q hq
  by_cases h0 : q ≤ 0
  · exact ⟨0,true,by simp [compare,h0]⟩
  by_cases hq1 : 1 ≤ q
  · exact ⟨0,false,by simp [compare,h0,hq1]⟩
  have hq0 : 0 < q := lt_of_not_ge h0
  have hqu : q < 1 := lt_of_not_ge hq1
  have ht := cdf_candidate_tight a b q ha hb hq0 hqu
  have he := cdf_candidate_eventually a b q ha hb hq0 hqu
  have hm := beta_strict_mono (a:ℝ) b (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hq' : (q:ℝ) ∈ Icc 0 1 := ⟨by exact_mod_cast hq0.le,by exact_mod_cast hqu.le⟩
  have hz' : quantile a b p ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have hlt' : betaI a b q < (p:ℝ) := hzp ▸ hm hq' hz' hlt
    obtain ⟨n,hn,hu⟩ := (he.and (ht.high.eventually (Iio_mem_nhds hlt'))).exists
    have hu' : (cdfCandidate a b q n).hi < p := by exact_mod_cast hu
    exact ⟨n,true,by simp [compare,h0,hq1,hn,hu']⟩
  · have hgt' : (p:ℝ) < betaI a b q := hzp ▸ hm hz' hq' hgt
    obtain ⟨n,hn,hl⟩ := (he.and (ht.low.eventually (Ioi_mem_nhds hgt'))).exists
    have hl' : p < (cdfCandidate a b q n).lo := by exact_mod_cast hl
    have hnot : ¬ (cdfCandidate a b q n).hi < p := by
      have he := (cdf_box_sound _ _ _ _ _ hn).2.2.2.2
      exact not_lt_of_ge (hl'.le.trans (by exact_mod_cast he.1.trans he.2))
    exact ⟨n,false,by simp [compare,h0,hq1,hn,hnot,hl']⟩

def inverse (a b p tol : ℚ) (fuel : ℕ) : Option (ℕ × Interval) :=
  if 0 < a ∧ 0 < b ∧ 0 < p ∧ p < 1 ∧ 0 < tol then
    AdaptiveInverse.inverseAdaptive (compare a b p) ⟨0,1⟩ tol fuel
  else none

theorem inverse_sound (a b p tol : ℚ) (fuel k : ℕ) (out : Interval) (h : inverse a b p tol fuel = some (k,out)) :
    Encloses out (quantile a b p) ∧ |(AdaptiveInverse.center out:ℝ)-quantile a b p| ≤ (tol:ℝ)/2 := by
  unfold inverse at h
  split at h
  next hg =>
    have hz := (quantile_spec (a:ℝ) b p (by exact_mod_cast hg.1) (by exact_mod_cast hg.2.1)
      (by exact_mod_cast hg.2.2.1) (by exact_mod_cast hg.2.2.2.1)).1
    exact AdaptiveInverse.inverse_adaptive_sound _ _ (compare_sound a b p hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1)
      ⟨0,1⟩ ⟨by simpa using hz.1.le,by simpa using hz.2.le⟩ tol fuel k out h
  next _ => contradiction

theorem inverse_eventual (a b p tol : ℚ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) (ht : 0 < tol) :
    ∃ fuel k out, inverse a b p tol fuel = some (k,out) := by
  have hz := (quantile_spec (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)).1
  obtain ⟨fuel,k,out,h⟩ := AdaptiveInverse.inverse_adaptive_eventual _ _ (compare_sound a b p ha hb hp h1)
    (compare_decides a b p ha hb hp h1) ⟨0,1⟩ ⟨by simpa using hz.1.le,by simpa using hz.2.le⟩ tol ht
  exact ⟨fuel,k,out,by simpa [inverse,ha,hb,hp,h1,ht] using h⟩

end AxiomADResearch.BetaAdaptiveReference
