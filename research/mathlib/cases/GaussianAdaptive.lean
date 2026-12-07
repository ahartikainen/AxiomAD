module
public import OwenTConvergence
public import AdaptiveSqrtIntervals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace AxiomADResearch.GaussianAdaptive
open Filter Set MeasureTheory RationalQuadrature IntervalConvergence AdaptiveGrid OwenTConvergence AdaptiveSqrtIntervals
open scoped Topology
set_option maxHeartbeats 800000

noncomputable def density (b t : ℝ) : ℝ := Real.exp (-b*t^2)
noncomputable def cdf (b x : ℝ) : ℝ := (∫ t in Iic x, density b t)/Real.sqrt (Real.pi/b)
noncomputable def erfc (x : ℝ) : ℝ := 2*(1-cdf 1 x)

theorem density_continuous (b : ℝ) : Continuous (density b) := by unfold density; fun_prop

theorem density_integrable (b : ℝ) (hb : 0 < b) : Integrable (density b) :=
  integrable_exp_neg_mul_sq hb

theorem cdf_centered (b x : ℝ) (hb : 0 < b) :
    cdf b x = 1/2 + (∫ t in 0..x, density b t)/Real.sqrt (Real.pi/b) := by
  have hi := density_integrable b hb
  have he := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x) hi.integrableOn hi.integrableOn
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) hi.integrableOn hi.integrableOn
  have hfull : (∫ t, density b t) = Real.sqrt (Real.pi/b) := integral_gaussian b
  have hhalf : (∫ t in Ioi (0:ℝ), density b t) = Real.sqrt (Real.pi/b)/2 := integral_gaussian_Ioi b
  rw [hfull,hhalf] at hsum
  have hp := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  unfold cdf
  apply (div_eq_iff hp.ne').mpr
  field_simp [hp.ne']
  linarith

theorem erfc_tail (x : ℝ) : erfc x = 2*(∫ t in Ioi x, density 1 t)/Real.sqrt Real.pi := by
  have hi := density_integrable 1 (by norm_num)
  have he := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
  have hfull : (∫ t, density 1 t) = Real.sqrt Real.pi := by simpa [density] using integral_gaussian 1
  rw [hfull] at he
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  unfold erfc cdf
  rw [div_one]
  field_simp [hp.ne']
  linarith

theorem cdf_derivative (b x : ℝ) (hb : 0 < b) : HasDerivAt (cdf b) (density b x/Real.sqrt (Real.pi/b)) x := by
  have he : cdf b = fun x => 1/2 + (∫ t in 0..x, density b t)/Real.sqrt (Real.pi/b) := funext (fun x => cdf_centered b x hb)
  rw [he]
  have hc := density_continuous b
  exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const _).const_add (1/2)

theorem cdf_strict_mono (b : ℝ) (hb : 0 < b) : StrictMono (cdf b) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(cdf_derivative b x hb).deriv]
  unfold density
  positivity

theorem cdf_continuous (b : ℝ) (hb : 0 < b) : Continuous (cdf b) :=
  continuous_iff_continuousAt.mpr (fun x => (cdf_derivative b x hb).continuousAt)

theorem cdf_at_bot (b : ℝ) : Tendsto (cdf b) atBot (𝓝 0) := by
  unfold cdf
  simpa only [zero_div,id_eq] using (tendsto_integral_Iic_zero (f := density b) tendsto_id).div_const (Real.sqrt (Real.pi/b))

theorem cdf_at_top (b : ℝ) (hb : 0 < b) : Tendsto (cdf b) atTop (𝓝 1) := by
  have hi := density_integrable b hb
  have hp := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  have he : cdf b = fun x => 1-(∫ t in Ioi x, density b t)/Real.sqrt (Real.pi/b) := by
    funext x
    have hs := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
    have hh : (∫ t, density b t) = Real.sqrt (Real.pi/b) := integral_gaussian b
    rw [hh] at hs
    unfold cdf
    field_simp [hp.ne']
    linarith
  rw [he]
  have ht := (tendsto_integral_Ioi_zero (μ := volume) (f := density b) tendsto_id).div_const (Real.sqrt (Real.pi/b))
  simpa only [zero_div,sub_zero,id_eq] using (tendsto_const_nhds (x := (1:ℝ))).sub ht

theorem quantile_exists_unique (b p : ℝ) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) : ∃! x, cdf b x = p := by
  obtain ⟨a,ha⟩ := ((cdf_at_bot b).eventually (Iio_mem_nhds hp)).exists
  obtain ⟨d,hd⟩ := ((cdf_at_top b hb).eventually (Ioi_mem_nhds h1)).exists
  have ha' : cdf b a < p := ha
  have hd' : p < cdf b d := hd
  have had := (cdf_strict_mono b hb).le_iff_le.mp (ha'.le.trans hd'.le)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc had (cdf_continuous b hb).continuousOn ⟨ha'.le,hd'.le⟩
  exact ⟨z,hz,fun y hy => (cdf_strict_mono b hb).injective (hy.trans hz.symm)⟩

theorem erfc_exists_unique (p : ℝ) (hp : 0 < p) (h2 : p < 2) : ∃! x, erfc x = p := by
  obtain ⟨z,hz,hu⟩ := quantile_exists_unique 1 (1-p/2) (by norm_num) (by linarith) (by linarith)
  refine ⟨z,by change 2*(1-cdf 1 z)=p; rw [hz]; ring,?_⟩
  intro x hx
  apply hu
  change 2*(1-cdf 1 x)=p at hx
  linarith

def kernelBox (b : ℚ) (n : ℕ) (t : Interval) : Interval := expInterval (scale (-b) (square t)) n

theorem kernel_box_sound (b : ℚ) (n : ℕ) (t : Interval) (x : ℝ) (hx : Encloses t x) :
    Encloses (kernelBox b n t) (density b x) := by
  simpa only [kernelBox,density,Rat.cast_neg] using exp_interval_sound _ n _ (scale_sound (-b) _ _ (square_sound t x hx))

theorem kernel_box_consistent (b : ℚ) : Consistent (kernelBox b) (density b) := by
  intro ns t x hn hx
  simpa only [kernelBox,density,Rat.cast_neg] using exp_interval_tight atTop _ ns _ (scale_tight atTop (-b) _ _ (square_tight atTop _ _ hx)) hn

def normalizerBox (b : ℚ) (n : ℕ) : Interval := sqrtInterval (scale (1/b) (positivePi n)) n

theorem normalizer_sound (b : ℚ) (n : ℕ) (hb : 0 < b) : Encloses (normalizerBox b n) (Real.sqrt (Real.pi/b)) := by
  have he := sqrt_interval_sound (scale (1/b) (positivePi n)) n _ (scale_sound (1/b) _ _ (positive_pi_sound n)) (by
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    push_cast
    positivity)
  unfold normalizerBox
  convert he using 2
  push_cast
  ring

theorem normalizer_tight (b : ℚ) (hb : 0 < b) : Tight atTop (normalizerBox b) (Real.sqrt (Real.pi/b)) := by
  have he := sqrt_interval_tight atTop _ id _ (scale_tight atTop (1/b) _ _ positive_pi_tight) tendsto_id (by
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    push_cast
    positivity)
  have heq : ((1/b:ℚ):ℝ)*Real.pi = Real.pi/(b:ℝ) := by push_cast; ring
  change Tight atTop (fun n => normalizerBox b n) _
  simpa only [normalizerBox,id_eq,heq] using he

def rawCdf (b x : ℚ) (n : ℕ) : Interval :=
  plus (point (1/2)) (product (OwenTNumericalJets.integrate n (point x) (kernelBox b n)) (positiveInv (normalizerBox b n)))

def certifyCdf (b x : ℚ) (n : ℕ) : Option Interval :=
  if 0 < b ∧ 0 < (normalizerBox b n).lo then some (rawCdf b x n) else none

theorem raw_cdf_sound (b x : ℚ) (n : ℕ) (hb : 0 < b) (hp : 0 < (normalizerBox b n).lo) :
    Encloses (rawCdf b x n) (cdf b x) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [cdf_centered _ _ hb']
  have hi := OwenTNumericalJets.integrate_sound n (point x) x (point_sound x) _ _ (density_continuous b)
    (fun t z hz => kernel_box_sound b n t z hz)
  have he := plus_sound _ _ _ _ (point_sound (1/2)) (product_sound _ _ _ _ hi
    (positive_inv_sound _ _ (normalizer_sound b n hb) hp))
  simpa [rawCdf,div_eq_mul_inv] using he

theorem certify_cdf_sound (b x : ℚ) (n : ℕ) (v : Interval) (h : certifyCdf b x n = some v) : Encloses v (cdf b x) := by
  unfold certifyCdf at h
  split at h
  next hg => cases h; exact raw_cdf_sound b x n hg.1 hg.2
  next _ => contradiction

theorem raw_cdf_tight (b x : ℚ) (hb : 0 < b) : Tight atTop (rawCdf b x) (cdf b x) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [cdf_centered _ _ hb']
  have hi := integrate_tight x _ _ (kernel_box_consistent b) (kernel_box_sound b) (density_continuous b)
  have he := plus_tight atTop _ _ _ _ (const_tight atTop (1/2)) (product_tight atTop _ _ _ _ hi
    (positive_inv_tight atTop _ _ (normalizer_tight b hb) (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb'))))
  change Tight atTop (fun n => rawCdf b x n) _
  simpa [rawCdf,div_eq_mul_inv] using he

theorem certify_cdf_eventual (b x : ℚ) (hb : 0 < b) : ∀ᶠ n in atTop, certifyCdf b x n = some (rawCdf b x n) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  filter_upwards [eventual_positive atTop _ _ (normalizer_tight b hb) (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb'))] with n hn
  simp [certifyCdf,hb,hn]

/-- True means the probe is strictly below the quantile, false strictly
    above. Ambiguous comparisons never become guesses. -/
def compareBox (v : Interval) (p : ℚ) : Option Bool :=
  if v.hi < p then some true else if p < v.lo then some false else none

theorem compare_box_sound (v : Interval) (p : ℚ) (x : ℝ) (hv : Encloses v x) (s : Bool)
    (h : compareBox v p = some s) : if s then x < (p:ℝ) else (p:ℝ) < x := by
  unfold compareBox at h
  split at h
  next hh => cases h; exact hv.2.trans_lt (by exact_mod_cast hh)
  next _ =>
    split at h
    next hh => cases h; exact (show (p:ℝ) < v.lo by exact_mod_cast hh).trans_le hv.1
    next _ => contradiction

def compareCdf (b p q : ℚ) (n : ℕ) : Option Bool := (certifyCdf b q n).bind (fun v => compareBox v p)

theorem compare_cdf_sound (b p q : ℚ) (n : ℕ) (z : ℝ) (hb : 0 < b) (hz : cdf b z = p)
    (s : Bool) (h : compareCdf b p q n = some s) : if s then (q:ℝ) ≤ z else z ≤ (q:ℝ) := by
  obtain ⟨v,hv,hs⟩ := Option.bind_eq_some_iff.mp h
  have he := compare_box_sound v p (cdf b q) (certify_cdf_sound b q n v hv) s hs
  have hm := cdf_strict_mono b (by exact_mod_cast hb)
  rw [← hz] at he
  cases s
  · exact (hm.lt_iff_lt.mp he).le
  · exact (hm.lt_iff_lt.mp he).le

theorem compare_cdf_eventual (b p q : ℚ) (z : ℝ) (hb : 0 < b) (hz : cdf b z = p) (hq : (q:ℝ) ≠ z) :
    ∀ᶠ n in atTop, ∃ s, compareCdf b p q n = some s := by
  have ht := raw_cdf_tight b q hb
  have hne : cdf b q ≠ (p:ℝ) := by
    rw [← hz]
    exact fun h => hq ((cdf_strict_mono b (by exact_mod_cast hb)).injective h)
  rcases lt_or_gt_of_ne hne with hh | hh
  · filter_upwards [certify_cdf_eventual b q hb,ht.high.eventually (Iio_mem_nhds hh)] with n hn hp
    have hp' : (rawCdf b q n).hi < p := by exact_mod_cast hp
    exact ⟨true,by simp [compareCdf,hn,compareBox,hp']⟩
  · filter_upwards [certify_cdf_eventual b q hb,ht.low.eventually (Ioi_mem_nhds hh)] with n hn hp
    have hp' : p < (rawCdf b q n).lo := by exact_mod_cast hp
    have hs := certify_cdf_sound _ _ _ _ hn
    have hle : (rawCdf b q n).lo ≤ (rawCdf b q n).hi := by exact_mod_cast hs.1.trans hs.2
    exact ⟨false,by simp [compareCdf,hn,compareBox,hp',not_lt_of_ge (hp'.le.trans hle)]⟩

def normalCompare (p q : ℚ) (n : ℕ) : Option Bool := compareCdf (1/2) p q n

def erfcCompare (p q : ℚ) (n : ℕ) : Option Bool := compareCdf 1 (1-p/2) q n

theorem normal_compare_sound (p q : ℚ) (n : ℕ) (z : ℝ) (hz : cdf (1/2) z = p) (s : Bool)
    (h : normalCompare p q n = some s) : if s then (q:ℝ) ≤ z else z ≤ (q:ℝ) :=
  compare_cdf_sound (1/2) p q n z (by norm_num) (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hz) s h

theorem normal_compare_eventual (p q : ℚ) (z : ℝ) (hz : cdf (1/2) z = p) (hq : (q:ℝ) ≠ z) :
    ∀ᶠ n in atTop, ∃ s, normalCompare p q n = some s :=
  compare_cdf_eventual (1/2) p q z (by norm_num) (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hz) hq

theorem erfc_compare_sound (p q : ℚ) (n : ℕ) (z : ℝ) (hz : erfc z = p) (s : Bool)
    (h : erfcCompare p q n = some s) : if s then (q:ℝ) ≤ z else z ≤ (q:ℝ) := by
  apply compare_cdf_sound 1 (1-p/2) q n z (by norm_num) _ s h
  unfold erfc at hz
  push_cast
  linarith

theorem erfc_compare_eventual (p q : ℚ) (z : ℝ) (hz : erfc z = p) (hq : (q:ℝ) ≠ z) :
    ∀ᶠ n in atTop, ∃ s, erfcCompare p q n = some s := by
  apply compare_cdf_eventual 1 (1-p/2) q z (by norm_num) _ hq
  unfold erfc at hz
  push_cast
  linarith

end AxiomADResearch.GaussianAdaptive
