import WeightedProbabilityIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace AxiomADResearch.IncompleteBetaCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open LogGammaCertificate WeightedProbabilityIntegrals Real Set MeasureTheory
open scoped Topology

noncomputable def betaDensity (a b t : ℝ) : ℝ := t^(a-1)*(1-t)^(b-1)
noncomputable def betaNorm (a b : ℝ) : ℝ := Real.Gamma a*Real.Gamma b/Real.Gamma (a+b)
noncomputable def betaI (a b x : ℝ) : ℝ := (∫ t in 0..x, betaDensity a b t)/betaNorm a b

theorem beta_norm_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < betaNorm a b := by
  unfold betaNorm
  positivity

theorem beta_norm_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    betaNorm a b = ∫ t in 0..1, betaDensity a b t := by
  apply Complex.ofReal_inj.mp
  unfold betaNorm
  push_cast
  rw [← Complex.Gamma_ofReal,← Complex.Gamma_ofReal,← Complex.Gamma_ofReal,Complex.ofReal_add]
  rw [← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hb)]
  unfold Complex.betaIntegral
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  simp only [betaDensity]
  rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.1,Complex.ofReal_cpow (by linarith [ht.2] : 0 ≤ 1-t)]
  push_cast
  rfl

theorem beta_i_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : betaI a b 1 = 1 := by
  unfold betaI
  rw [← beta_norm_integral a b ha hb,div_self (beta_norm_pos a b ha hb).ne']

theorem beta_i_zero (a b : ℝ) : betaI a b 0 = 0 := by simp [betaI]

theorem beta_multiplier_continuous (b l r : ℝ) (_hr : l ≤ r) (hu : r < 1) :
    ContinuousOn (fun t : ℝ => (1-t)^(b-1)) (Icc l r) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  exact ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by change 1-t ≠ 0; linarith [ht.2])))

theorem beta_integrable (a b l r : ℝ) (ha : 0 < a) (hr : l ≤ r) (hu : r < 1) :
    IntervalIntegrable (betaDensity a b) volume l r := by
  apply (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a-1)).mul_continuousOn
  rw [uIcc_of_le hr]
  exact beta_multiplier_continuous _ _ _ hr hu

/-- The factor (1-t)^(b-1) is monotone, with the direction depending on b.
    Taking both endpoints avoids a trusted branch on the native exponent. -/
theorem beta_multiplier_range (b l r t : ℝ) (ht : t ∈ Icc l r) (hr : r < 1) :
    min ((1-l)^(b-1)) ((1-r)^(b-1)) ≤ (1-t)^(b-1) ∧
      (1-t)^(b-1) ≤ max ((1-l)^(b-1)) ((1-r)^(b-1)) := by
  have hl : 0 < 1-l := by linarith [ht.1,ht.2]
  have ht' : 0 < 1-t := by linarith [ht.2]
  have hr' : 0 < 1-r := by linarith
  by_cases hb : 0 ≤ b-1
  · have h1 := Real.rpow_le_rpow hr'.le (show 1-r ≤ 1-t by linarith [ht.2]) hb
    have h2 := Real.rpow_le_rpow ht'.le (show 1-t ≤ 1-l by linarith [ht.1]) hb
    exact ⟨(min_le_right _ _).trans h1,h2.trans (le_max_left _ _)⟩
  · have h1 := Real.rpow_le_rpow_of_nonpos ht' (show 1-t ≤ 1-l by linarith [ht.1]) (le_of_not_ge hb)
    have h2 := Real.rpow_le_rpow_of_nonpos hr' (show 1-r ≤ 1-t by linarith [ht.2]) (le_of_not_ge hb)
    exact ⟨(min_le_left _ _).trans h1,h2.trans (le_max_right _ _)⟩

def betaCell (a b l r : ℚ) (order : ℕ) : Option Bounds :=
  if r < 1 then do
    let m ← powerMass a l r order
    let u ← powFull (1-l) (b-1) order
    let v ← powFull (1-r) (b-1) order
    pure (product m ⟨min u.lo v.lo,max u.hi v.hi⟩)
  else none

theorem beta_cell_sound (a b l r : ℚ) (order : ℕ) (v : Bounds)
    (h : betaCell a b l r order = some v) : v.encloses (∫ t in (l:ℝ)..(r:ℝ), betaDensity a b t) := by
  unfold betaCell at h
  split at h
  next hu =>
    cases hm : powerMass a l r order <;> simp [hm] at h
    next m =>
      cases hl : powFull (1-l) (b-1) order <;> simp [hl] at h
      next u =>
        cases hr : powFull (1-r) (b-1) order <;> simp [hr] at h
        next w =>
          subst v
          obtain ⟨ha,hlo,hle,he⟩ := power_mass_sound _ _ _ _ _ hm
          have hl' := (pow_full_sound _ _ _ _ hl).2
          have hr' := (pow_full_sound _ _ _ _ hr).2
          push_cast at hl' hr'
          have hle' : (l:ℝ) ≤ r := by exact_mod_cast hle
          have hu' : (r:ℝ) < 1 := by exact_mod_cast hu
          apply weighted_product_sound (a:ℝ) l r m ⟨min u.lo w.lo,max u.hi w.hi⟩
            (fun t => (1-t)^((b:ℝ)-1)) (by exact_mod_cast ha) (by exact_mod_cast hlo)
            hle' (beta_multiplier_continuous _ _ _ hle' hu') _ he
          intro t ht
          have h := beta_multiplier_range (b:ℝ) l r t ht hu'
          unfold Bounds.encloses
          push_cast
          exact ⟨(min_le_min hl'.1 hr'.1).trans h.1,h.2.trans (max_le_max hl'.2 hr'.2)⟩
  next _ => contradiction

/-- Gamma-ratio normalizer is independently certified. -/
def betaNormFull (a b : ℚ) (n order : ℕ) : Option Bounds := do
  let u ← lgammaFull a n order
  let v ← lgammaFull b n order
  let w ← lgammaFull (a+b) n order
  expInterval (add (add u v) (neg w)) order

theorem beta_norm_full_sound (a b : ℚ) (n order : ℕ) (v : Bounds)
    (h : betaNormFull a b n order = some v) :
    0 < a ∧ 0 < b ∧ v.encloses (betaNorm a b) := by
  unfold betaNormFull at h
  cases hu : lgammaFull a n order <;> simp [hu] at h
  next u =>
    cases hv : lgammaFull b n order <;> simp [hv] at h
    next w =>
      cases hw : lgammaFull (a+b) n order <;> simp [hw] at h
      next z =>
        obtain ⟨ha,he⟩ := lgamma_full_sound _ _ _ _ hu
        obtain ⟨hb,hf⟩ := lgamma_full_sound _ _ _ _ hv
        obtain ⟨_,hg⟩ := lgamma_full_sound _ _ _ _ hw
        push_cast at hg
        have hs := add_sound _ _ _ _ (add_sound _ _ _ _ he hf) (neg_sound _ _ hg)
        have ht := exp_interval_sound _ _ _ order hs h
        have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
        have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
        unfold GammaDerivativeCertificates.lgamma at ht
        rw [← Real.log_mul (Real.Gamma_pos_of_pos ha').ne' (Real.Gamma_pos_of_pos hb').ne',
          ← sub_eq_add_neg,← Real.log_div (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne',
          Real.exp_log (by positivity)] at ht
        exact ⟨ha,hb,ht⟩

def betaIFull (a b x : ℚ) (depth n order : ℕ) : Option Bounds :=
  if 0 < a ∧ 0 < b ∧ 0 ≤ x ∧ x ≤ 1 then
    if x = 1 then some ⟨1,1⟩ else do
      let v ← splitIntegral (fun l r => betaCell a b l r order) depth 0 x
      let z ← betaNormFull a b n order
      quotient v z
  else none

theorem beta_i_full_sound (a b x : ℚ) (depth n order : ℕ) (v : Bounds)
    (h : betaIFull a b x depth n order = some v) :
    0 < a ∧ 0 < b ∧ 0 ≤ x ∧ x ≤ 1 ∧ v.encloses (betaI a b x) := by
  unfold betaIFull at h
  split at h
  next hx =>
    have ha : 0 < (a:ℝ) := by exact_mod_cast hx.1
    have hb : 0 < (b:ℝ) := by exact_mod_cast hx.2.1
    refine ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,?_⟩
    split at h
    next he =>
      simp only [Option.some.injEq] at h
      subst v
      rw [he,Rat.cast_one,beta_i_one _ _ ha hb]
      norm_num [Bounds.encloses]
    next he =>
      have hu : x < 1 := lt_of_le_of_ne hx.2.2.2 he
      cases hv : splitIntegral (fun l r => betaCell a b l r order) depth 0 x <;> simp [hv] at h
      next c =>
        cases hz : betaNormFull a b n order <;> simp [hz] at h
        next z =>
          have hs := split_integral_sound _ (betaDensity a b) 0 x
            (fun l r w _ _ _ hh => beta_cell_sound a b l r order w hh)
            (fun l r _ hl hr => beta_integrable a b l r ha (by exact_mod_cast hl) (by exact_mod_cast hr.trans_lt hu))
            depth 0 x c le_rfl hx.2.2.1 le_rfl hv
          have ht := (quotient_sound _ _ _ _ _ hs (beta_norm_full_sound _ _ _ _ _ hz).2.2 h).2
          simpa only [Rat.cast_zero,betaI] using ht
  next _ => contradiction

theorem beta_i_x_derivative (a b x : ℝ) (ha : 0 < a) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (betaI a b) (betaDensity a b x/betaNorm a b) x := by
  have hc : ContinuousAt (betaDensity a b) x := by
    unfold betaDensity
    exact (continuousAt_id.rpow_const (Or.inl hx.ne')).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by change 1-x ≠ 0; linarith)))
  have hm : StronglyMeasurable (betaDensity a b) := by
    unfold betaDensity
    apply Measurable.stronglyMeasurable
    fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (beta_integrable a b 0 x ha hx.le h1)
    hm.stronglyMeasurableAtFilter hc).div_const _

theorem beta_density_reflect (a b t : ℝ) : betaDensity b a (1-t) = betaDensity a b t := by
  unfold betaDensity
  rw [sub_sub_cancel,mul_comm]

theorem beta_reflection (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    betaI a b x + betaI b a (1-x) = 1 := by
  have hn : betaNorm b a = betaNorm a b := by unfold betaNorm; rw [mul_comm,add_comm b a]
  rcases eq_or_lt_of_le hx with hzero | hx'
  · subst x
    rw [sub_zero,beta_i_zero,beta_i_one _ _ hb ha,zero_add]
  rcases eq_or_lt_of_le h1 with hone | h1'
  · subst x
    rw [sub_self,beta_i_one _ _ ha hb,beta_i_zero,add_zero]
  have hi := beta_integrable a b 0 x ha hx h1'
  have hr := beta_integrable b a 0 (1-x) hb (by linarith) (by linarith)
  have hs : IntervalIntegrable (betaDensity a b) volume x 1 := by
    have he := hr.comp_sub_left 1
    rw [sub_sub_cancel,sub_zero] at he
    simpa only [beta_density_reflect] using he.symm
  have he : (∫ t in x..1, betaDensity a b t) = ∫ t in 0..(1-x), betaDensity b a t := by
    simpa only [beta_density_reflect,sub_self] using
      (intervalIntegral.integral_comp_sub_left (f := betaDensity b a) (a := x) (b := 1) 1)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi hs
  rw [he,← beta_norm_integral _ _ ha hb] at hadd
  unfold betaI
  rw [hn,← add_div,hadd,div_self (beta_norm_pos _ _ ha hb).ne']

/-- Evaluate the complementary beta tail directly with swapped shapes and
    reflected threshold; do not subtract a rounded probability from one. -/
def betaCcdfFull (a b x : ℚ) (depth n order : ℕ) : Option Bounds :=
  betaIFull b a (1-x) depth n order

theorem beta_ccdf_full_sound (a b x : ℚ) (depth n order : ℕ) (v : Bounds)
    (h : betaCcdfFull a b x depth n order = some v) :
    0 < a ∧ 0 < b ∧ 0 ≤ x ∧ x ≤ 1 ∧ v.encloses (1-betaI a b x) := by
  obtain ⟨hb,ha,hx,h1,he⟩ := beta_i_full_sound _ _ _ _ _ _ _ h
  have hx' : 0 ≤ x := by linarith
  have h1' : x ≤ 1 := by linarith
  have hr := beta_reflection (a:ℝ) b x (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hx') (by exact_mod_cast h1')
  push_cast at he
  have heq : betaI (b:ℝ) a (1-(x:ℝ)) = 1-betaI a b x := by linarith
  rw [heq] at he
  exact ⟨ha,hb,hx',h1',he⟩

theorem beta_density_derivative (a b x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (betaDensity a b) (betaDensity a b x*((a-1)/x-(b-1)/(1-x))) x := by
  have hl := Real.hasDerivAt_rpow_const (p := a-1) (Or.inl hx.ne')
  have hr : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have hh := hr.rpow_const (p := b-1) (Or.inl (by linarith))
  have hd := hl.mul hh
  convert hd using 1
  · rfl
  · unfold betaDensity
    rw [Real.rpow_sub hx (a-1) 1,Real.rpow_one,Real.rpow_sub (by linarith : 0 < 1-x) (b-1) 1,Real.rpow_one]
    ring

theorem beta_i_x_second_derivative (a b x : ℝ) (ha : 0 < a) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (deriv (betaI a b)) (betaDensity a b x*((a-1)/x-(b-1)/(1-x))/betaNorm a b) x := by
  have he : (fun t => betaDensity a b t/betaNorm a b) =ᶠ[𝓝 x] deriv (betaI a b) := by
    filter_upwards [Ioo_mem_nhds hx h1] with t ht
    exact (beta_i_x_derivative a b t ha ht.1 ht.2).deriv.symm
  exact ((beta_density_derivative a b x hx h1).div_const _).congr_of_eventuallyEq he.symm

end AxiomADResearch.IncompleteBetaCertificates
