import IncompleteGammaCertificates
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace AxiomADResearch.IncompleteGammaTail
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open LogGammaCertificate WeightedProbabilityIntegrals IncompleteGammaCertificates
open Real Set MeasureTheory

/-- Beyond a checked cutoff T, the log density is bounded by an exponential
    with decay rate 1/2. Valid even when 0<a<1. -/
theorem gamma_tail_density_bound (a T t : ℝ) (hT : 0 < T) (ht : T ≤ t)
    (ha : a-1 ≤ T/2) :
    gammaDensity a t ≤ gammaDensity a T*Real.exp (-(t-T)/2) := by
  have ht' : 0 < t := hT.trans_le ht
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht' hT)
  rw [Real.log_div ht'.ne' hT.ne'] at hlog
  have hlog' : Real.log t-Real.log T ≤ (t-T)/T := by
    rw [sub_div,div_self hT.ne']
    exact hlog
  have hs : (a-1)*(Real.log t-Real.log T) ≤ (t-T)/2 := by
    by_cases h : 0 ≤ a-1
    · have h1 := mul_le_mul_of_nonneg_left hlog' h
      have h2 := mul_le_mul_of_nonneg_right ha (div_nonneg (sub_nonneg.mpr ht) hT.le)
      have he : T/2*((t-T)/T) = (t-T)/2 := by field_simp
      linarith only [h1,h2,he]
    · have h1 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
        (sub_nonneg.mpr (Real.log_le_log hT ht))
      linarith
  unfold gammaDensity
  rw [Real.rpow_def_of_pos ht',Real.rpow_def_of_pos hT,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply Real.exp_monotone
  linarith only [hs,show (Real.log t)*(a-1) - (Real.log T)*(a-1) = (a-1)*(Real.log t-Real.log T) by ring]

theorem gamma_tail_remainder (a T : ℝ) (ha : 0 < a) (hT : 0 < T) (hcut : a-1 ≤ T/2) :
    0 ≤ (∫ t in Ioi T, gammaDensity a t) ∧
      (∫ t in Ioi T, gammaDensity a t) ≤ 2*gammaDensity a T := by
  have hi : IntegrableOn (gammaDensity a) (Ioi 0) := by
    change IntegrableOn (fun t : ℝ => t^(a-1)*Real.exp (-t)) (Ioi 0)
    simpa only [mul_comm] using Real.GammaIntegral_convergent ha
  have hi' := hi.mono_set (show Ioi T ⊆ Ioi 0 from fun _ ht => hT.trans ht)
  let C := gammaDensity a T*Real.exp (T/2)
  have he : IntegrableOn (fun t : ℝ => C*Real.exp (-(1/2)*t)) (Ioi T) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) T).const_mul C
  have h := setIntegral_mono_on hi' he measurableSet_Ioi (fun t ht => by
    have hb := gamma_tail_density_bound a T t hT ht.le hcut
    have hid : C*Real.exp (-(1/2)*t) = gammaDensity a T*Real.exp (-(t-T)/2) := by
      dsimp [C]
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    rwa [hid])
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun t ht => by
    unfold gammaDensity; exact mul_nonneg (Real.rpow_nonneg (hT.trans ht).le _) (Real.exp_pos _).le),?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0)] at h
  have heq : C * (-Real.exp (-(1/2)*T)/(-(1/2))) = 2*gammaDensity a T := by
    dsimp [C]
    have he : Real.exp (T/2)*Real.exp (-(1/2)*T) = 1 := by
      rw [← Real.exp_add,show T/2+ -(1/2)*T = 0 by ring,Real.exp_zero]
    nlinarith only [congrArg (fun z => 2*gammaDensity a T*z) he]
  rwa [heq] at h

theorem gamma_tail_split (a x T : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hT : x ≤ T) :
    (∫ t in Ioi x, gammaDensity a t) =
      (∫ t in x..T, gammaDensity a t)+(∫ t in Ioi T, gammaDensity a t) := by
  have h1 := gamma_q_tail a x ha hx
  have h2 := gamma_q_tail a T ha (hx.trans hT)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (gamma_integrable a 0 x ha) (gamma_integrable a x T ha)
  unfold gammaQ gammaP at h1 h2
  field_simp [(Real.Gamma_pos_of_pos ha).ne'] at h1 h2
  linarith

def gammaDensityFull (a t : ℚ) (order : ℕ) : Option Bounds := do
  let p ← powFull t (a-1) order
  let e ← expFull (-t) order
  pure (product p e)

theorem gamma_density_full_sound (a t : ℚ) (order : ℕ) (b : Bounds)
    (h : gammaDensityFull a t order = some b) : b.encloses (gammaDensity a t) := by
  unfold gammaDensityFull at h
  cases hp : powFull t (a-1) order <;> simp [hp] at h
  next p =>
    cases he : expFull (-t) order <;> simp [he] at h
    next e =>
      subst b
      have h1 := (pow_full_sound _ _ _ _ hp).2
      have h2 := exp_full_sound _ _ _ he
      push_cast at h1 h2
      exact product_sound _ _ _ _ h1 h2

/-- Direct Q certificate: integrate from x to T, add [0,2*density(T)],
    normalize. No subtraction from one, no assertion of a sharp tail bound. -/
def gammaQDirect (a x T : ℚ) (depth n order : ℕ) : Option Bounds :=
  if 0 < a ∧ 0 ≤ x ∧ x ≤ T ∧ 0 < T ∧ a-1 ≤ T/2 then do
    let b ← splitIntegral (fun l r => gammaCell a l r order) depth x T
    let d ← gammaDensityFull a T order
    let g ← gammaFull a n order
    quotient ⟨b.lo,b.hi+2*d.hi⟩ g
  else none

theorem gamma_q_direct_sound (a x T : ℚ) (depth n order : ℕ) (b : Bounds)
    (h : gammaQDirect a x T depth n order = some b) :
    0 < a ∧ 0 ≤ x ∧ b.encloses (gammaQ a x) := by
  unfold gammaQDirect at h
  split at h
  next hx =>
    cases hb : splitIntegral (fun l r => gammaCell a l r order) depth x T <;> simp [hb] at h
    next c =>
      cases hd : gammaDensityFull a T order <;> simp [hd] at h
      next d =>
        cases hg : gammaFull a n order <;> simp [hg] at h
        next g =>
          have ha : 0 < (a:ℝ) := by exact_mod_cast hx.1
          have hx' : 0 ≤ (x:ℝ) := by exact_mod_cast hx.2.1
          have hT : (x:ℝ) ≤ T := by exact_mod_cast hx.2.2.1
          have hT' : 0 < (T:ℝ) := by exact_mod_cast hx.2.2.2.1
          have hcut : (a:ℝ)-1 ≤ (T:ℝ)/2 := by exact_mod_cast hx.2.2.2.2
          have he := split_integral_sound _ (gammaDensity a) x T
            (fun l r v _ _ _ hh => gamma_cell_sound a l r order v hh)
            (fun l r _ _ _ => gamma_integrable a l r ha) depth x T c le_rfl hx.2.2.1 le_rfl hb
          have ht := gamma_tail_remainder (a:ℝ) T ha hT' hcut
          have hs := gamma_density_full_sound _ _ _ _ hd
          have hc : (⟨c.lo,c.hi+2*d.hi⟩ : Bounds).encloses (∫ t in Ioi (x:ℝ), gammaDensity a t) := by
            rw [gamma_tail_split _ _ _ ha hx' hT]
            unfold Bounds.encloses
            push_cast
            exact ⟨by linarith only [he.1,ht.1],by linarith only [he.2,ht.2,hs.2]⟩
          have hv := (quotient_sound _ _ _ _ _ hc (gamma_full_sound _ _ _ _ hg).2 h).2
          rw [← gamma_q_tail _ _ ha hx'] at hv
          exact ⟨hx.1,hx.2.1,hv⟩
  next _ => contradiction

end AxiomADResearch.IncompleteGammaTail
