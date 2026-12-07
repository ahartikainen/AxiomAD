import CertifiedBisection
import FiniteJetCertificates

namespace AxiomADResearch.NormalTailJets
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open NormalDistributionCertificates NormalQuantileExistence InverseNormalCertificate GaussianTailCertificates
open ShapeJetCertificates TrigRangeCertificates FiniteJetCertificates Real Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def hazard (z : ℝ) : ℝ := normalPdf z / normalCcdf z

theorem normal_cdf_pos (z : ℝ) : 0 < normalCdf z := by
  by_cases hz : z ≤ 0
  · exact gaussian_tail_positive _ _ (by norm_num) (by linarith)
  · have h0 : 0 < normalCdf 0 := gaussian_tail_positive _ _ (by norm_num) (by norm_num)
    exact h0.trans_le (normal_cdf_strict_mono.monotone (le_of_not_ge hz))

theorem normal_ccdf_pos (z : ℝ) : 0 < normalCcdf z := by
  simpa only [normalCdf,neg_neg,normalCcdf] using normal_cdf_pos (-z)

theorem ccdf_derivative (z : ℝ) : HasDerivAt normalCcdf (-normalPdf z) z := by
  have h := (normal_cdf_derivative z).const_sub 1
  have he : (fun t => 1-normalCdf t) = normalCcdf := by
    funext t
    have ht := gaussian_reflection (1/2) t (by norm_num)
    change normalCdf t = 1-normalCcdf t at ht
    linarith
  rwa [he] at h

theorem log_ccdf_derivative (z : ℝ) : HasDerivAt (fun t => Real.log (normalCcdf t)) (-hazard z) z := by
  simpa only [hazard,neg_div] using (ccdf_derivative z).log (normal_ccdf_pos z).ne'

theorem hazard_derivative (z : ℝ) : HasDerivAt hazard (-z*hazard z+hazard z^2) z := by
  have h := (normal_pdf_derivative z).div (ccdf_derivative z) (normal_ccdf_pos z).ne'
  convert h using 1
  · rfl
  · unfold hazard
    field_simp [(normal_ccdf_pos z).ne']
    ring

theorem log_ccdf_second (z : ℝ) :
    HasDerivAt (deriv (fun t => Real.log (normalCcdf t))) (z*hazard z-hazard z^2) z := by
  have he : (fun t => -hazard t) = deriv (fun t => Real.log (normalCcdf t)) := by
    funext t
    exact (log_ccdf_derivative t).deriv.symm
  rw [← he]
  convert (hazard_derivative z).neg using 1
  ring

theorem ccdf_shifted (z : ℝ) : normalCcdf z = normalPdf z*shiftedIntegral z (1/2) := by
  unfold normalCcdf gaussianTail normalPdf
  rw [gaussian_tail_translate]
  rw [show (2:ℝ)*(1/2)*z = z by ring, show (-(1/2:ℝ))*z^2 = -z^2/2 by ring,
    show Real.pi/(1/2) = 2*Real.pi by ring]
  ring

theorem hazard_shifted (z : ℝ) (_hz : 0 ≤ z) : hazard z = 1/shiftedIntegral z (1/2) := by
  unfold hazard
  rw [ccdf_shifted]
  field_simp [(normal_pdf_pos z).ne', (shifted_positive z (1/2) _hz (by norm_num)).ne']

theorem log_pdf_formula (z : ℝ) : Real.log (normalPdf z) = -z^2/2-Real.log (2*Real.pi)/2 := by
  unfold normalPdf
  rw [Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.2 (by positivity)).ne',Real.log_exp,Real.log_sqrt (by positivity)]

def logPdfFull (z : ℚ) (p order : ℕ) : Option Bounds := do
  let l ← logInterval (scale (piBounds p) 2) order
  pure (shift (scale l (-1/2)) (-z^2/2))

theorem log_pdf_full_sound (z : ℚ) (p order : ℕ) (b : Bounds)
    (h : logPdfFull z p order = some b) : b.encloses (Real.log (normalPdf z)) := by
  unfold logPdfFull at h
  rcases Option.bind_eq_some_iff.mp h with ⟨l,hl,h⟩
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  have hp := scale_sound _ 2 _ (pi_bounds_sound p)
  push_cast at hp
  have he := log_interval_sound _ _ _ _ hp hl
  have hf := shift_sound _ (-z^2/2) _ (scale_sound _ (-1/2) _ he)
  push_cast at hf
  rw [log_pdf_formula]
  convert hf using 1
  ring

/-- In the small tail the ratio is computed directly from the translated
integral; in the large tail use the difference of certified logarithms. -/
def hazardFull (z h : ℚ) (n p order : ℕ) : Option Bounds :=
  if 0 ≤ z then do
    let j ← shiftedFull z (1/2) h n order
    quotient ⟨1,1⟩ j
  else do
    let l ← logPdfFull z p order
    let q ← normalLogCcdfFull z h n p order
    expInterval (subBounds l q) order

theorem hazard_full_sound (z h : ℚ) (n p order : ℕ) (b : Bounds)
    (hb : hazardFull z h n p order = some b) : b.encloses (hazard z) := by
  unfold hazardFull at hb
  split at hb
  next hz =>
    rcases Option.bind_eq_some_iff.mp hb with ⟨j,hj,hb⟩
    have he := shifted_full_sound _ _ _ _ _ _ hj
    push_cast at he
    rw [hazard_shifted _ (by exact_mod_cast hz)]
    exact (quotient_sound _ _ _ _ _ (by norm_num [Bounds.encloses] : (⟨1,1⟩ : Bounds).encloses 1) he hb).2
  next _ =>
    rcases Option.bind_eq_some_iff.mp hb with ⟨l,hl,hb⟩
    rcases Option.bind_eq_some_iff.mp hb with ⟨q,hq,hb⟩
    have he := sub_bounds_sound _ _ _ _ (log_pdf_full_sound _ _ _ _ hl) (normal_log_ccdf_full_sound _ _ _ _ _ _ hq)
    have hf := exp_interval_sound _ _ _ _ he hb
    simpa only [Real.exp_sub,Real.exp_log (normal_pdf_pos _),Real.exp_log (normal_ccdf_pos _),hazard] using hf

structure ScalarJet where
  value : Bounds
  first : Bounds
  second : Bounds

def normalLogTailJet (z h : ℚ) (n p order : ℕ) : Option ScalarJet := do
  let v ← normalLogCcdfFull z h n p order
  let r ← hazardFull z h n p order
  pure ⟨v,neg r,subBounds (scale r z) (product r r)⟩

theorem normal_log_tail_jet_sound (z h : ℚ) (n p order : ℕ) (v : ScalarJet)
    (hv : normalLogTailJet z h n p order = some v) :
    v.value.encloses (Real.log (normalCcdf z)) ∧ v.first.encloses (-hazard z) ∧
    v.second.encloses ((z:ℝ)*hazard z-hazard z^2) := by
  unfold normalLogTailJet at hv
  rcases Option.bind_eq_some_iff.mp hv with ⟨a,ha,hv⟩
  rcases Option.bind_eq_some_iff.mp hv with ⟨r,hr,hv⟩
  simp only [Option.pure_def,Option.some.injEq] at hv
  subst v
  have he := hazard_full_sound _ _ _ _ _ _ hr
  exact ⟨normal_log_ccdf_full_sound _ _ _ _ _ _ ha,neg_sound _ _ he,
    by simpa only [pow_two] using sub_bounds_sound _ _ _ _ (scale_sound _ z _ he) (product_sound _ _ _ _ he he)⟩

theorem log_tail_curve_first (z : ℝ → ℝ) (t dz : ℝ) (h : HasDerivAt z dz t) :
    HasDerivAt (fun u => Real.log (normalCcdf (z u))) (-hazard (z t)*dz) t :=
  (log_ccdf_derivative (z t)).comp t h

theorem log_tail_curve_second (z dz : ℝ → ℝ) (t ddz : ℝ)
    (h : HasDerivAt z (dz t) t) (hd : HasDerivAt dz ddz t) :
    HasDerivAt (fun u => -hazard (z u)*dz u)
      ((z t*hazard (z t)-hazard (z t)^2)*(dz t)^2-hazard (z t)*ddz) t := by
  have hc := (((hazard_derivative (z t)).comp t h).neg).mul hd
  convert hc using 1
  · rfl
  · simp only [Function.comp_def, Pi.neg_apply]; ring

/-- Standardization including active scale: x, mu, sigma are curves. -/
theorem standardize_first (x mu sigma : ℝ → ℝ) (t dx dm ds : ℝ)
    (hx : HasDerivAt x dx t) (hm : HasDerivAt mu dm t) (hs : HasDerivAt sigma ds t)
    (hpos : 0 < sigma t) : HasDerivAt (fun u => (x u-mu u)/sigma u)
      ((dx-dm-(x t-mu t)/sigma t*ds)/sigma t) t := by
  convert (hx.sub hm).div hs hpos.ne' using 1
  simp only [Pi.sub_apply]
  field_simp [hpos.ne']

theorem standardize_second (z dx dm ds sigma : ℝ → ℝ) (t ddx ddm dds : ℝ)
    (hpos : 0 < sigma t) (hs : HasDerivAt sigma (ds t) t)
    (hz : HasDerivAt z ((dx t-dm t-z t*ds t)/sigma t) t)
    (hx : HasDerivAt dx ddx t) (hm : HasDerivAt dm ddm t) (hd : HasDerivAt ds dds t) :
    HasDerivAt (fun u => (dx u-dm u-z u*ds u)/sigma u)
      ((ddx-ddm-z t*dds-2*ds t*((dx t-dm t-z t*ds t)/sigma t))/sigma t) t := by
  convert ((hx.sub hm).sub (hz.mul hd)).div hs hpos.ne' using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  field_simp [hpos.ne']
  ring

/-- Directional value/first/second certificate for an affine location-scale
path. cdf=true uses the reflected standardized coordinate. -/
def normalLocationScaleJet (cdf : Bool) (x mu sigma dx dm ds h : ℚ)
    (n p order : ℕ) : Option ScalarJet :=
  if 0 < sigma then do
    let sign : ℚ := if cdf then -1 else 1
    let z := (x-mu)/sigma
    let dz := (dx-dm-z*ds)/sigma
    let ddz := -2*ds*dz/sigma
    let v ← normalLogTailJet (sign*z) h n p order
    pure ⟨v.value,scale v.first (sign*dz),add (scale v.second ((sign*dz)^2)) (scale v.first (sign*ddz))⟩
  else none

theorem normal_location_scale_jet_sound (cdf : Bool) (x mu sigma dx dm ds h : ℚ)
    (n p order : ℕ) (v : ScalarJet) (hv : normalLocationScaleJet cdf x mu sigma dx dm ds h n p order = some v) :
    0 < sigma ∧
    let sign : ℝ := if cdf then -1 else 1
    let z := ((x:ℝ)-mu)/sigma
    let dz := ((dx:ℝ)-dm-z*ds)/sigma
    let ddz := -2*ds*dz/sigma
    v.value.encloses (Real.log (normalCcdf (sign*z))) ∧
    v.first.encloses ((-hazard (sign*z))*(sign*dz)) ∧
    v.second.encloses (((sign*z)*hazard (sign*z)-hazard (sign*z)^2)*(sign*dz)^2-hazard (sign*z)*(sign*ddz)) := by
  unfold normalLocationScaleJet at hv
  split at hv
  next hs =>
    rcases Option.bind_eq_some_iff.mp hv with ⟨j,hj,hv⟩
    simp only [Option.pure_def,Option.some.injEq] at hv
    subst v
    obtain ⟨ha,hb,hc⟩ := normal_log_tail_jet_sound _ _ _ _ _ _ hj
    refine ⟨hs,?_⟩
    dsimp only
    cases cdf <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> push_cast at *
    all_goals
      refine ⟨ha,?_,?_⟩
      · convert scale_sound _ _ _ hb using 1
        push_cast
        ring
      · convert add_sound _ _ _ _ (scale_sound _ _ _ hc) (scale_sound _ _ _ hb) using 1
        push_cast
        ring
  next _ => contradiction

end AxiomADResearch.NormalTailJets
