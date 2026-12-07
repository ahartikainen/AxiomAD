import NormalDistributionCertificates

namespace AxiomADResearch.InverseNormalCertificate
open BinaryRangeReduction NormalDistributionCertificates
open MeasureTheory Set Real

theorem normal_cdf_strict_mono : StrictMono normalCdf := by
  intro x y hxy
  rw [normal_cdf_integral,normal_cdf_integral]
  have hi : Integrable (fun t : ℝ => Real.exp (-t^2/2)) := by
    convert integrable_exp_neg_mul_sq (show (0:ℝ)<1/2 by norm_num) using 1
    funext t
    congr 1
    ring
  have hp : 0 < ∫ t in x..y, Real.exp (-t^2/2) := by
    apply intervalIntegral.integral_pos hxy
    · fun_prop
    · intro t _
      positivity
    · exact ⟨x,⟨le_rfl,hxy.le⟩,Real.exp_pos _⟩
  have he := intervalIntegral.integral_Iic_sub_Iic (a := x) (b := y) hi.integrableOn hi.integrableOn
  have hd : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 (by positivity)
  apply (div_lt_div_iff_of_pos_right hd).2
  linarith

/-- Independent quantile checker. It checks both proposed endpoints against
    the exact CDF; no trust in the native inverse routine or its stopping rule. -/
def quantileBracket (p lo hi h : ℚ) (n precision order : ℕ) : Option Bounds := do
  if 0 < p ∧ p < 1 ∧ lo ≤ hi then
    let a ← normalCdfFull lo h n precision order
    let b ← normalCdfFull hi h n precision order
    if a.hi ≤ p ∧ p ≤ b.lo then some ⟨lo,hi⟩ else none
  else none

theorem quantile_bracket_sound (p lo hi h : ℚ) (n precision order : ℕ) (b : Bounds)
    (hc : quantileBracket p lo hi h n precision order = some b) :
    0 < p ∧ p < 1 ∧ ∀ z : ℝ, normalCdf z = (p:ℝ) → b.encloses z := by
  unfold quantileBracket at hc
  split at hc
  next hp =>
    cases ha : normalCdfFull lo h n precision order <;> simp [ha] at hc
    next a =>
      cases hd : normalCdfFull hi h n precision order <;> simp [hd] at hc
      next d =>
        obtain ⟨hb,heq⟩ := hc
        subst b
        refine ⟨hp.1,hp.2.1,?_⟩
        intro z hz
        have he := normal_cdf_full_sound _ _ _ _ _ _ ha
        have hf := normal_cdf_full_sound _ _ _ _ _ _ hd
        have hl : (a.hi:ℝ) ≤ p := by exact_mod_cast hb.1
        have hu : (p:ℝ) ≤ d.lo := by exact_mod_cast hb.2
        exact ⟨normal_cdf_strict_mono.le_iff_le.mp (by rw [hz]; exact he.2.trans hl),
          normal_cdf_strict_mono.le_iff_le.mp (by rw [hz]; exact hu.trans hf.1)⟩
  next _ => contradiction

end AxiomADResearch.InverseNormalCertificate
