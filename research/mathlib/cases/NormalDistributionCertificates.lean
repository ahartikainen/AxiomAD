import GaussianTailCertificates

namespace AxiomADResearch.NormalDistributionCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates GaussianTailCertificates
open Real Set MeasureTheory

theorem gaussian_reflection (b a : ℝ) (hb : 0 < b) : gaussianTail b (-a) = 1-gaussianTail b a := by
  have hi := integrable_exp_neg_mul_sq hb
  have hs := intervalIntegral.integral_Iic_add_Ioi (b := a) hi.integrableOn hi.integrableOn
  rw [integral_gaussian] at hs
  have he := integral_comp_neg_Ioi (-a) (fun t : ℝ => Real.exp (-b*t^2))
  simp only [neg_neg,neg_sq] at he
  have hp := Real.sqrt_pos.2 (div_pos Real.pi_pos hb)
  unfold gaussianTail
  rw [he]
  apply (div_eq_iff hp.ne').mpr
  rw [eq_sub_of_add_eq hs]
  field_simp [hp.ne']

theorem gaussian_tail_positive (b a : ℝ) (hb : 0 < b) (ha : 0 ≤ a) : 0 < gaussianTail b a := by
  unfold gaussianTail
  rw [gaussian_tail_translate]
  exact div_pos (mul_pos (Real.exp_pos _) (shifted_positive _ _ (by positivity) hb))
    (Real.sqrt_pos.2 (div_pos Real.pi_pos hb))

noncomputable def normalCdf (x : ℝ) : ℝ := gaussianTail (1/2) (-x)
noncomputable def normalCcdf (x : ℝ) : ℝ := gaussianTail (1/2) x
noncomputable def erfc (x : ℝ) : ℝ := 2*gaussianTail 1 x
noncomputable def erf (x : ℝ) : ℝ := 1-erfc x

theorem normal_cdf_integral (x : ℝ) : normalCdf x =
    (∫ t in Iic x, Real.exp (-t^2/2))/Real.sqrt (2*Real.pi) := by
  unfold normalCdf gaussianTail
  have he := integral_comp_neg_Ioi (-x) (fun t : ℝ => Real.exp (-(1/2)*t^2))
  simp only [neg_neg,neg_sq] at he
  rw [he]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Iic
    intro t _
    exact congrArg Real.exp (by ring)
  · congr 1
    ring

/-- Evaluate the smaller tail directly and obtain the larger probability
    by reflection. The mathematical log-tail does not first round its
    probability to binary64. -/
def tailFull (b x h : ℚ) (n p order : ℕ) : Option Bounds :=
  if 0 ≤ x then do
    let a ← logTailFull b x h n p order
    expInterval a order
  else do
    let a ← logTailFull b (-x) h n p order
    let v ← expInterval a order
    pure (shift (neg v) 1)

theorem tail_full_sound (b x h : ℚ) (n p order : ℕ) (v : Bounds)
    (hb : 0 < b) (hv : tailFull b x h n p order = some v) : v.encloses (gaussianTail b x) := by
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  unfold tailFull at hv
  split at hv
  next hx =>
    cases ha : logTailFull b x h n p order <;> simp [ha] at hv
    next a =>
      have he := exp_interval_sound a v _ order (log_tail_full_sound _ _ _ _ _ _ _ ha) hv
      rw [Real.exp_log (gaussian_tail_positive _ _ hbr (by exact_mod_cast hx))] at he
      exact he
  next hx =>
    cases ha : logTailFull b (-x) h n p order <;> simp [ha] at hv
    next a =>
      cases hd : expInterval a order <;> simp [hd] at hv
      next d =>
        subst v
        have he := exp_interval_sound a d _ order (log_tail_full_sound _ _ _ _ _ _ _ ha) hd
        have hx' : 0 ≤ (-(x:ℝ)) := by exact_mod_cast (neg_nonneg.mpr (le_of_not_ge hx))
        push_cast at he
        rw [Real.exp_log (gaussian_tail_positive _ _ hbr hx')] at he
        have hve := shift_sound _ 1 _ (neg_sound _ _ he)
        push_cast at hve
        rw [gaussian_reflection _ _ hbr] at hve
        convert hve using 1; ring

def logTailAll (b x h : ℚ) (n p order : ℕ) : Option Bounds :=
  if 0 ≤ x then logTailFull b x h n p order
  else do
    let a ← tailFull b x h n p order
    logInterval a order

theorem log_tail_all_sound (b x h : ℚ) (n p order : ℕ) (v : Bounds)
    (hb : 0 < b) (hv : logTailAll b x h n p order = some v) :
    v.encloses (Real.log (gaussianTail b x)) := by
  unfold logTailAll at hv
  split at hv
  · exact log_tail_full_sound _ _ _ _ _ _ _ hv
  · cases ha : tailFull b x h n p order <;> simp [ha] at hv
    next a => exact log_interval_sound _ _ _ _ (tail_full_sound _ _ _ _ _ _ _ hb ha) hv

def normalCdfFull (x h : ℚ) (n p order : ℕ) : Option Bounds := tailFull (1/2) (-x) h n p order

def normalLogCdfFull (x h : ℚ) (n p order : ℕ) : Option Bounds := logTailAll (1/2) (-x) h n p order

def normalCcdfFull (x h : ℚ) (n p order : ℕ) : Option Bounds := tailFull (1/2) x h n p order

def normalLogCcdfFull (x h : ℚ) (n p order : ℕ) : Option Bounds := logTailAll (1/2) x h n p order

theorem normal_cdf_full_sound (x h : ℚ) (n p order : ℕ) (v : Bounds)
    (hv : normalCdfFull x h n p order = some v) : v.encloses (normalCdf x) := by
  have he := tail_full_sound _ _ _ _ _ _ _ (by norm_num : (0:ℚ)<1/2) hv
  simpa only [normalCdf,Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat] using he

theorem normal_log_cdf_full_sound (x h : ℚ) (n p order : ℕ) (v : Bounds)
    (hv : normalLogCdfFull x h n p order = some v) : v.encloses (Real.log (normalCdf x)) := by
  have he := log_tail_all_sound _ _ _ _ _ _ _ (by norm_num : (0:ℚ)<1/2) hv
  simpa only [normalCdf,Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat] using he

theorem normal_ccdf_full_sound (x h : ℚ) (n p order : ℕ) (v : Bounds)
    (hv : normalCcdfFull x h n p order = some v) : v.encloses (normalCcdf x) := by
  have he := tail_full_sound _ _ _ _ _ _ _ (by norm_num : (0:ℚ)<1/2) hv
  simpa only [normalCcdf,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using he

theorem normal_log_ccdf_full_sound (x h : ℚ) (n p order : ℕ) (v : Bounds)
    (hv : normalLogCcdfFull x h n p order = some v) : v.encloses (Real.log (normalCcdf x)) := by
  have he := log_tail_all_sound _ _ _ _ _ _ _ (by norm_num : (0:ℚ)<1/2) hv
  simpa only [normalCcdf,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using he

def erfcFull (x h : ℚ) (n p order : ℕ) : Option Bounds := (tailFull 1 x h n p order).map (fun v => scale v 2)

def erfFull (x h : ℚ) (n p order : ℕ) : Option Bounds := (erfcFull x h n p order).map (fun v => shift (neg v) 1)

theorem erfc_full_sound (x h : ℚ) (n p order : ℕ) (v : Bounds)
    (hv : erfcFull x h n p order = some v) : v.encloses (erfc x) := by
  unfold erfcFull at hv
  cases ha : tailFull 1 x h n p order <;> simp [ha] at hv
  next a =>
    subst v
    have he := scale_sound a 2 _ (tail_full_sound _ _ _ _ _ _ _ (by norm_num : (0:ℚ)<1) ha)
    simpa only [erfc,Rat.cast_one,Rat.cast_ofNat] using he

theorem erf_full_sound (x h : ℚ) (n p order : ℕ) (v : Bounds)
    (hv : erfFull x h n p order = some v) : v.encloses (erf x) := by
  unfold erfFull at hv
  cases ha : erfcFull x h n p order <;> simp [ha] at hv
  next a =>
    subst v
    have he := shift_sound _ 1 _ (neg_sound _ _ (erfc_full_sound _ _ _ _ _ _ ha))
    simpa only [erf,Rat.cast_one,sub_eq_neg_add] using he

end AxiomADResearch.NormalDistributionCertificates
