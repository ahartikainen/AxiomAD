import IncompleteBetaCertificates
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace AxiomADResearch.ShapeMomentCalculus
open Real Set MeasureTheory Filter
open scoped Topology

/-- The domination required for differentiating a power-weighted moment.
    The exponents leave a positive margin from the nonintegrable endpoint. -/
theorem power_log_bound (a s t : ℝ) (k : ℕ) (ha : 0 < a)
    (hs : a/2 ≤ s ∧ s ≤ 2*a) (ht : 0 < t) :
    t^(s-1)*|Real.log t|^k ≤
      (1/(a/(4*(k+1))))^k * (t^(a/4-1) + t^(2*a+a/4-1)) := by
  let d : ℝ := a/(4*((k:ℝ)+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hdk : d*(k:ℝ) ≤ a/4 := by
    dsimp [d]
    have hp : (0:ℝ) < 4*((k:ℝ)+1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith
  have ht0 : 0 ≤ t := ht.le
  have hpow (e : ℝ) : (t^e/d)^k = (1/d)^k*t^(e*(k:ℝ)) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
    ring
  change _ ≤ (1/d)^k * _
  rcases le_or_gt t 1 with h | h
  · have hl : |Real.log t| ≤ t^(-d)/d := by
      rw [abs_of_nonpos (Real.log_nonpos ht0 h)]
      have hh := Real.neg_rpow_div_le_log ht0 hd
      rw [neg_div] at hh
      linarith
    calc
      _ ≤ t^(s-1)*(t^(-d)/d)^k := by gcongr
      _ = (1/d)^k*t^(s-1-d*(k:ℝ)) := by
        rw [hpow]; rw [show -d*(k:ℝ) = -(d*(k:ℝ)) by ring]
        rw [show s-1-d*(k:ℝ) = (s-1)+(-(d*(k:ℝ))) by ring, Real.rpow_add ht]; ring
      _ ≤ _ := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_ge ht h (by linarith [hs.1])).trans
          (le_add_of_nonneg_right (by positivity))
  · have hl : |Real.log t| ≤ t^d/d := by
      rw [abs_of_nonneg (Real.log_nonneg h.le)]
      exact Real.log_le_rpow_div ht0 hd
    calc
      _ ≤ t^(s-1)*(t^d/d)^k := by gcongr
      _ = (1/d)^k*t^(s-1+d*(k:ℝ)) := by rw [hpow,Real.rpow_add ht]; ring
      _ ≤ _ := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le h.le (by linarith [hs.2])).trans
          (le_add_of_nonneg_left (by positivity))

noncomputable def momentIntegrand (a : ℝ) (k : ℕ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  t^(a-1)*(Real.log t)^k*w t

noncomputable def moment (a x : ℝ) (k : ℕ) (w : ℝ → ℝ) : ℝ :=
  ∫ t in 0..x, momentIntegrand a k w t

/-- Pointwise derivative in the power parameter. -/
theorem moment_integrand_deriv (a t : ℝ) (k : ℕ) (w : ℝ → ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => momentIntegrand s k w t) (momentIntegrand a (k+1) w t) a := by
  have h := (((hasDerivAt_id a).sub_const 1).const_rpow ht).mul_const ((Real.log t)^k*w t)
  convert h using 1
  · simp [momentIntegrand,mul_assoc]
  · simp [momentIntegrand,pow_succ]; ring

noncomputable def momentBound (a : ℝ) (k : ℕ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1/(a/(4*(k+1))))^k * (t^(a/4-1) + t^(2*a+a/4-1)) * |w t|

theorem moment_bound_integrable (a x : ℝ) (k : ℕ) (w : ℝ → ℝ)
    (ha : 0 < a) (hx : 0 ≤ x) (hw : ContinuousOn w (Icc 0 x)) :
    IntervalIntegrable (momentBound a k w) volume 0 x := by
  have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := x) (by linarith : -1 < a/4-1)
  have h2 := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := x) (by linarith : -1 < 2*a+a/4-1)
  apply ((h1.add h2).const_mul _).mul_continuousOn
  rw [uIcc_of_le hx]
  exact hw.abs

theorem moment_bound (a s t : ℝ) (k : ℕ) (w : ℝ → ℝ)
    (ha : 0 < a) (hs : a/2 ≤ s ∧ s ≤ 2*a) (ht : 0 < t) :
    ‖momentIntegrand s k w t‖ ≤ momentBound a k w t := by
  unfold momentIntegrand momentBound
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  exact mul_le_mul_of_nonneg_right (power_log_bound a s t k ha hs ht) (abs_nonneg _)

theorem moment_integrable (a x : ℝ) (k : ℕ) (w : ℝ → ℝ)
    (ha : 0 < a) (hx : 0 ≤ x) (hw : ContinuousOn w (Icc 0 x)) (hm : Measurable w) :
    IntervalIntegrable (momentIntegrand a k w) volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (moment_bound_integrable a x k w ha hx hw)
  apply hi.mono'
  · apply Measurable.aestronglyMeasurable
    unfold momentIntegrand
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := x))] with t ht
    exact moment_bound a a t k w ha ⟨by linarith, by linarith⟩ ht.1

/-- Differentiation under the actual integral; no assumed differentiation rule or
    uniform continuity at the singular endpoint is required. -/
theorem moment_shape_deriv (a x : ℝ) (k : ℕ) (w : ℝ → ℝ)
    (ha : 0 < a) (hx : 0 ≤ x) (hw : ContinuousOn w (Icc 0 x)) (hm : Measurable w) :
    HasDerivAt (fun s => moment s x k w) (moment a x (k+1) w) a := by
  have hmeas (s : ℝ) (j : ℕ) : AEStronglyMeasurable (momentIntegrand s j w) (volume.restrict (uIoc 0 x)) := by
    apply Measurable.aestronglyMeasurable
    unfold momentIntegrand
    fun_prop
  have hs : Icc (a/2) (2*a) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hb : ∀ᵐ t ∂volume, t ∈ uIoc 0 x → ∀ s ∈ Icc (a/2) (2*a),
      ‖momentIntegrand s (k+1) w t‖ ≤ momentBound a (k+1) w t := by
    apply Eventually.of_forall
    intro t ht s hst
    rw [uIoc_of_le hx] at ht
    exact moment_bound a s t (k+1) w ha hst ht.1
  have hd : ∀ᵐ t ∂volume, t ∈ uIoc 0 x → ∀ s ∈ Icc (a/2) (2*a),
      HasDerivAt (fun z => momentIntegrand z k w t) (momentIntegrand s (k+1) w t) s := by
    apply Eventually.of_forall
    intro t ht s _
    rw [uIoc_of_le hx] at ht
    exact moment_integrand_deriv s t k w ht.1
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun s => hmeas s k) (moment_integrable a x k w ha hx hw hm)
    (hmeas a (k+1)) hb (moment_bound_integrable a x (k+1) w ha hx hw) hd).2

theorem moment_threshold_deriv (a x : ℝ) (k : ℕ) (w : ℝ → ℝ)
    (ha : 0 < a) (hx : 0 < x) (hw : ContinuousOn w (Icc 0 x))
    (hc : ContinuousAt w x) (hm : Measurable w) :
    HasDerivAt (fun y => moment a y k w) (momentIntegrand a k w x) x := by
  have hmeas : StronglyMeasurable (momentIntegrand a k w) := by
    apply Measurable.stronglyMeasurable
    unfold momentIntegrand
    fun_prop
  have hcont : ContinuousAt (momentIntegrand a k w) x := by
    unfold momentIntegrand
    exact ((continuousAt_id.rpow_const (Or.inl hx.ne')).mul
      ((Real.continuousAt_log hx.ne').pow k)).mul hc
  exact intervalIntegral.integral_hasDerivAt_right (moment_integrable a x k w ha hx.le hw hm)
    hmeas.stronglyMeasurableAtFilter hcont

end AxiomADResearch.ShapeMomentCalculus
