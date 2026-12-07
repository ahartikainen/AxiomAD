module
public import GammaPointConvergence
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace AxiomADResearch.BetaInverseReference
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1500000

-- The density, normalizer and first threshold derivative are ports of the
-- earlier integral-defined reference, not new independent definitions of
-- the mathematical function. The inverse proof below is new.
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


theorem full_integrable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (betaDensity a b) volume 0 1 := by
  have h := beta_integrable a b 0 (1/2) ha (by norm_num) (by norm_num)
  have hr := beta_integrable b a 0 (1/2) hb (by norm_num) (by norm_num)
  have he := hr.comp_sub_left 1
  rw [show (1:ℝ)-1/2 = 1/2 by ring,sub_zero] at he
  exact h.trans (by simpa only [beta_density_reflect] using he.symm)

theorem beta_continuous (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (betaI a b) (Icc 0 1) := by
  unfold betaI
  have h := intervalIntegral.continuousOn_primitive_interval' (full_integrable a b ha hb)
    (show (0:ℝ) ∈ uIcc 0 1 from left_mem_uIcc)
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at h
  exact h.div_const _

theorem beta_strict_mono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (betaI a b) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (beta_continuous a b ha hb)
  intro x hx
  rw [interior_Icc] at hx
  rw [(beta_i_x_derivative a b x ha hx.1 hx.2).deriv]
  unfold betaDensity
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (by linarith [hx.2]) _)) (beta_norm_pos a b ha hb)

theorem quantile_exists_unique (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    ∃! x, x ∈ Ioo (0:ℝ) 1 ∧ betaI a b x = p := by
  have him := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) (beta_continuous a b ha hb)
  rw [beta_i_zero,beta_i_one _ _ ha hb] at him
  obtain ⟨x,hx,he⟩ := him ⟨hp.le,h1.le⟩
  have h0 : 0 < x := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h,beta_i_zero] at he; linarith
    · exact h
  have hx1 : x < 1 := by
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h,beta_i_one _ _ ha hb] at he; linarith
    · exact h
  refine ⟨x,⟨⟨h0,hx1⟩,he⟩,?_⟩
  intro y hy
  exact (beta_strict_mono a b ha hb).injOn ⟨hy.1.1.le,hy.1.2.le⟩ hx (hy.2.trans he.symm)

noncomputable def quantile (a b p : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 < b ∧ 0 < p ∧ p < 1 then
    Classical.choose (quantile_exists_unique a b p h.1 h.2.1 h.2.2.1 h.2.2.2).exists
  else 0

theorem quantile_spec (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    quantile a b p ∈ Ioo (0:ℝ) 1 ∧ betaI a b (quantile a b p) = p := by
  unfold quantile
  rw [dite_eq_left ⟨ha,hb,hp,h1⟩]
  exact Classical.choose_spec (quantile_exists_unique a b p ha hb hp h1).exists

theorem quantile_continuous (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    ContinuousAt (quantile a b) p := by
  rw [Metric.continuousAt_iff]
  intro e he
  let z := quantile a b p
  obtain ⟨hz,hzp⟩ := quantile_spec a b p ha hb hp h1
  change z ∈ Ioo (0:ℝ) 1 at hz
  change betaI a b z = p at hzp
  let l := max 0 (z-e/2)
  let u := min 1 (z+e/2)
  have hl : l ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le (by norm_num) (by linarith [hz.2])⟩
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨le_min (by norm_num) (by linarith [hz.1]),min_le_left _ _⟩
  have hlz : l < z := max_lt hz.1 (by linarith)
  have hzu : z < u := lt_min hz.2 (by linarith)
  have hm := beta_strict_mono a b ha hb
  have hL : betaI a b l < p := hzp ▸ hm hl ⟨hz.1.le,hz.2.le⟩ hlz
  have hU : p < betaI a b u := hzp ▸ hm ⟨hz.1.le,hz.2.le⟩ hu hzu
  let d := min (min p (1-p)) (min (p-betaI a b l) (betaI a b u-p))
  have hd : 0 < d := lt_min (lt_min hp (by linarith)) (lt_min (by linarith) (by linarith))
  refine ⟨d,hd,?_⟩
  intro q hq
  rw [Real.dist_eq,abs_lt] at hq
  have hdp : d ≤ p := (min_le_left _ _).trans (min_le_left _ _)
  have hd1 : d ≤ 1-p := (min_le_left _ _).trans (min_le_right _ _)
  have hdL : d ≤ p-betaI a b l := (min_le_right _ _).trans (min_le_left _ _)
  have hdU : d ≤ betaI a b u-p := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hqz,hqs⟩ := quantile_spec a b q ha hb (by linarith) (by linarith)
  have hqlo : l < quantile a b q := by
    by_contra! h
    have he := hm.monotoneOn ⟨hqz.1.le,hqz.2.le⟩ hl h
    rw [hqs] at he
    linarith
  have hqhi : quantile a b q < u := by
    by_contra! h
    have he := hm.monotoneOn hu ⟨hqz.1.le,hqz.2.le⟩ h
    rw [hqs] at he
    linarith
  rw [Real.dist_eq,abs_lt]
  change -e < quantile a b q-z ∧ quantile a b q-z < e
  constructor <;> linarith [le_max_right 0 (z-e/2),min_le_right 1 (z+e/2)]

noncomputable def pdf (a b x : ℝ) : ℝ := betaDensity a b x/betaNorm a b

noncomputable def score (a b x : ℝ) : ℝ := (a-1)/x-(b-1)/(1-x)

theorem pdf_positive (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    0 < pdf a b x := by
  unfold pdf betaDensity
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (by linarith) _)) (beta_norm_pos a b ha hb)

theorem quantile_derivative (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    HasDerivAt (quantile a b) (1/pdf a b (quantile a b p)) p := by
  have h := (quantile_spec a b p ha hb hp h1).1
  rw [one_div]
  apply HasDerivAt.of_local_left_inverse (quantile_continuous a b p ha hb hp h1)
    (beta_i_x_derivative a b _ ha h.1 h.2) (pdf_positive a b _ ha hb h.1 h.2).ne'
  filter_upwards [Ioo_mem_nhds hp h1] with q hq
  exact (quantile_spec a b q ha hb hq.1 hq.2).2

theorem inverse_slope_derivative (a b z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (h1 : z < 1) :
    HasDerivAt (fun x => 1/pdf a b x) (-score a b z/pdf a b z) z := by
  have hd : HasDerivAt (pdf a b) (pdf a b z * score a b z) z := by
    have h := (beta_density_derivative a b z hz h1).div_const (betaNorm a b)
    convert h using 1
    · rfl
    · unfold pdf score
      ring
  have he := hd.inv (pdf_positive a b z ha hb hz h1).ne'
  simp only [one_div]
  apply he.congr_deriv
  field_simp [(pdf_positive a b z ha hb hz h1).ne']

theorem quantile_second (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    HasDerivAt (deriv (quantile a b))
      (-score a b (quantile a b p)/(pdf a b (quantile a b p))^2) p := by
  have hq := (quantile_spec a b p ha hb hp h1).1
  have h := (inverse_slope_derivative a b _ ha hb hq.1 hq.2).comp p (quantile_derivative a b p ha hb hp h1)
  have he : (fun q => 1/pdf a b (quantile a b q)) =ᶠ[𝓝 p] deriv (quantile a b) := by
    filter_upwards [Ioo_mem_nhds hp h1] with q hq
    exact (quantile_derivative a b q ha hb hq.1 hq.2).deriv.symm
  apply (h.congr_of_eventuallyEq he.symm).congr_deriv
  ring

end AxiomADResearch.BetaInverseReference
