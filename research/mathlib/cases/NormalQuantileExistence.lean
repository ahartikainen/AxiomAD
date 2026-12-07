import InverseNormalCertificate
import Mathlib.Analysis.Calculus.Deriv.Inverse

namespace AxiomADResearch.NormalQuantileExistence
open BinaryRangeReduction NormalDistributionCertificates InverseNormalCertificate
open MeasureTheory Set Real Filter
open scoped Topology

noncomputable def normalPdf (x : ℝ) : ℝ := Real.exp (-x^2/2)/Real.sqrt (2*Real.pi)

theorem normal_pdf_pos (x : ℝ) : 0 < normalPdf x := by unfold normalPdf; positivity

theorem normal_cdf_derivative (x : ℝ) : HasDerivAt normalCdf (normalPdf x) x := by
  let f : ℝ → ℝ := fun t => Real.exp (-t^2/2)
  have hi : Integrable f := by
    convert integrable_exp_neg_mul_sq (show (0:ℝ)<1/2 by norm_num) using 1
    funext t
    dsimp [f]
    congr 1
    ring
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (a := x) (b := x)
    (hc.intervalIntegrable x x) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hh := (hd.const_add (∫ t in Iic x, f t)).div_const (Real.sqrt (2*Real.pi))
  convert hh using 1
  funext y
  rw [normal_cdf_integral]
  change (∫ t in Iic y, f t)/_ = ((∫ t in Iic x, f t) + ∫ t in x..y, f t)/_
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  ring
  rfl

theorem normal_cdf_continuous : Continuous normalCdf :=
  continuous_iff_continuousAt.mpr fun x => (normal_cdf_derivative x).continuousAt

theorem normal_cdf_atBot : Tendsto normalCdf atBot (𝓝 0) := by
  change Tendsto (fun x => normalCdf x) atBot (𝓝 0)
  simp_rw [normal_cdf_integral]
  simpa only [zero_div,id_eq] using
    (tendsto_integral_Iic_zero (f := fun t : ℝ => Real.exp (-t^2/2)) tendsto_id).div_const (Real.sqrt (2*Real.pi))

theorem normal_cdf_atTop : Tendsto normalCdf atTop (𝓝 1) := by
  have he : ∀ x : ℝ, normalCdf x = 1-normalCcdf x := fun x => gaussian_reflection _ _ (by norm_num)
  change Tendsto (fun x => normalCdf x) atTop (𝓝 1)
  simp_rw [he]
  have ht : Tendsto normalCcdf atTop (𝓝 0) := by
    unfold normalCcdf GaussianTailCertificates.gaussianTail
    simpa only [zero_div,id_eq] using
      (tendsto_integral_Ioi_zero (f := fun t : ℝ => Real.exp (-(1/2)*t^2)) tendsto_id).div_const (Real.sqrt (Real.pi/(1/2)))
  simpa only [sub_zero] using tendsto_const_nhds.sub ht

/-- The conditional bracket from round 20 is now non-vacuous on every
    interior probability, independently of any numerical solver. -/
theorem normal_quantile_exists_unique (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    ∃! x : ℝ, normalCdf x = p := by
  obtain ⟨a,ha⟩ := (normal_cdf_atBot.eventually (Iio_mem_nhds hp)).exists
  obtain ⟨b,hb⟩ := (normal_cdf_atTop.eventually (Ioi_mem_nhds h1)).exists
  have ha' : normalCdf a < p := ha
  have hb' : p < normalCdf b := hb
  have hab : a ≤ b := normal_cdf_strict_mono.le_iff_le.mp (ha'.le.trans hb'.le)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hab normal_cdf_continuous.continuousOn ⟨ha'.le,hb'.le⟩
  exact ⟨z,hz,fun y hy => normal_cdf_strict_mono.injective (hy.trans hz.symm)⟩

noncomputable def normalQuantile (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 then Classical.choose (normal_quantile_exists_unique p h.1 h.2).exists else 0

theorem normal_quantile_spec (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    normalCdf (normalQuantile p) = p := by
  unfold normalQuantile
  rw [dite_eq_left ⟨hp,h1⟩]
  exact Classical.choose_spec (normal_quantile_exists_unique p hp h1).exists

theorem quantile_bracket_encloses_quantile (p lo hi h : ℚ) (n precision order : ℕ) (b : Bounds)
    (hc : quantileBracket p lo hi h n precision order = some b) : b.encloses (normalQuantile p) := by
  obtain ⟨hp,h1,he⟩ := quantile_bracket_sound _ _ _ _ _ _ _ _ hc
  exact he _ (normal_quantile_spec _ (by exact_mod_cast hp) (by exact_mod_cast h1))

theorem normal_quantile_continuousAt (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    ContinuousAt normalQuantile p := by
  rw [Metric.continuousAt_iff]
  intro e he
  let z := normalQuantile p
  have hz : normalCdf z = p := normal_quantile_spec _ hp h1
  have hl : normalCdf (z-e) < p := by rw [← hz]; exact normal_cdf_strict_mono (by linarith)
  have hu : p < normalCdf (z+e) := by rw [← hz]; exact normal_cdf_strict_mono (by linarith)
  let d := min (min p (1-p)) (min (p-normalCdf (z-e)) (normalCdf (z+e)-p))
  have hd : 0 < d := by dsimp [d]; exact lt_min (lt_min hp (by linarith)) (lt_min (by linarith) (by linarith))
  refine ⟨d,hd,?_⟩
  intro q hq
  rw [Real.dist_eq,abs_lt] at hq
  have hdp : d ≤ p := (min_le_left _ _).trans (min_le_left _ _)
  have hd1 : d ≤ 1-p := (min_le_left _ _).trans (min_le_right _ _)
  have hdl : d ≤ p-normalCdf (z-e) := (min_le_right _ _).trans (min_le_left _ _)
  have hdu : d ≤ normalCdf (z+e)-p := (min_le_right _ _).trans (min_le_right _ _)
  have hqspec := normal_quantile_spec q (by linarith) (by linarith)
  have hqlo : z-e < normalQuantile q := normal_cdf_strict_mono.lt_iff_lt.mp (by rw [hqspec]; linarith)
  have hqhi : normalQuantile q < z+e := normal_cdf_strict_mono.lt_iff_lt.mp (by rw [hqspec]; linarith)
  rw [Real.dist_eq,abs_lt]
  change -e < normalQuantile q-z ∧ normalQuantile q-z < e
  constructor <;> linarith

theorem normal_quantile_derivative (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    HasDerivAt normalQuantile (normalPdf (normalQuantile p))⁻¹ p := by
  apply HasDerivAt.of_local_left_inverse (normal_quantile_continuousAt p hp h1)
    (normal_cdf_derivative _) (normal_pdf_pos _).ne'
  filter_upwards [Ioo_mem_nhds hp h1] with q hq
  exact normal_quantile_spec q hq.1 hq.2

theorem normal_pdf_derivative (x : ℝ) : HasDerivAt normalPdf (-x*normalPdf x) x := by
  have harg : HasDerivAt (fun t : ℝ => -t^2/2) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).neg.div_const 2) using 1
    · rfl
    · simp only [id_eq,Nat.cast_ofNat]
      ring
  have hd := harg.exp.div_const (Real.sqrt (2*Real.pi))
  convert hd using 1
  · rfl
  · unfold normalPdf
    ring

theorem normal_quantile_second_derivative (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    HasDerivAt (deriv normalQuantile)
      (normalQuantile p / (normalPdf (normalQuantile p))^2) p := by
  have hq := normal_quantile_derivative p hp h1
  have hd := ((normal_pdf_derivative (normalQuantile p)).comp p hq).inv (normal_pdf_pos _).ne'
  have he : (fun q => (normalPdf (normalQuantile q))⁻¹) =ᶠ[𝓝 p] deriv normalQuantile := by
    filter_upwards [Ioo_mem_nhds hp h1] with q hq'
    exact (normal_quantile_derivative q hq'.1 hq'.2).deriv.symm
  have hd' : HasDerivAt (fun q => (normalPdf (normalQuantile q))⁻¹)
      (normalQuantile p / (normalPdf (normalQuantile p))^2) p := by
    convert hd using 1
    · rfl
    · dsimp [Function.comp_def]
      field_simp [(normal_pdf_pos (normalQuantile p)).ne']
  exact hd'.congr_of_eventuallyEq he.symm

end AxiomADResearch.NormalQuantileExistence
