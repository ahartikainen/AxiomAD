import ShapeJetCertificates
import IncompleteGammaTail

namespace AxiomADResearch.UpperGammaMoments
open ShapeMomentCalculus NormalizedShapeMoments IncompleteGammaShape IncompleteGammaTail
open IncompleteGammaCertificates ShapeNumericalCertificates ShapeJetCertificates
open WeightedProbabilityIntegrals BinaryRangeReduction StableRangeCertificates
open SignedIntervalCertificates GammaDerivativeCertificates LogGammaCertificate
open Real Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 4000000

noncomputable def upperRaw (a x : ℝ) (k : ℕ) : ℝ :=
  ∫ t in Ioi x, momentIntegrand a k (fun t => Real.exp (-t)) t

noncomputable def upperMoment (a x : ℝ) (k : ℕ) : ℝ := upperRaw a x k / Real.Gamma a

theorem bound_integrable (a x : ℝ) (k : ℕ) (ha : 0 < a) (hx : 0 ≤ x) :
    IntegrableOn (momentBound a k (fun t => Real.exp (-t))) (Ioi x) := by
  have h1 := Real.GammaIntegral_convergent (show 0 < a/4 by positivity)
  have h2 := Real.GammaIntegral_convergent (show 0 < 2*a+a/4 by positivity)
  have hi := (h1.add h2).const_mul ((1/(a/(4*(k+1))))^k)
  have he : momentBound a k (fun t => Real.exp (-t)) =
      fun t => (1/(a/(4*(k+1))))^k * (Real.exp (-t)*t^(a/4-1)+Real.exp (-t)*t^(2*a+a/4-1)) := by
    funext t
    unfold momentBound
    rw [abs_of_pos (Real.exp_pos _)]
    ring
  rw [he]
  exact IntegrableOn.mono_set hi (Ioi_subset_Ioi hx)

theorem upper_integrable (a x : ℝ) (k : ℕ) (ha : 0 < a) (hx : 0 ≤ x) :
    IntegrableOn (momentIntegrand a k (fun t => Real.exp (-t))) (Ioi x) := by
  apply (bound_integrable a x k ha hx).mono'
  · apply Measurable.aestronglyMeasurable
    unfold momentIntegrand
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := x))] with t ht
    exact moment_bound a a t k _ ha ⟨by linarith, by linarith⟩ (hx.trans_lt ht)

theorem upper_raw_shape (a x : ℝ) (k : ℕ) (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (fun s => upperRaw s x k) (upperRaw a x (k+1)) a := by
  have hs : Icc (a/2) (2*a) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hm (s : ℝ) (j : ℕ) : AEStronglyMeasurable
      (momentIntegrand s j (fun t => Real.exp (-t))) (volume.restrict (Ioi x)) := by
    apply Measurable.aestronglyMeasurable
    unfold momentIntegrand
    fun_prop
  have hb : ∀ᵐ t ∂volume.restrict (Ioi x), ∀ s ∈ Icc (a/2) (2*a),
      ‖momentIntegrand s (k+1) (fun t => Real.exp (-t)) t‖ ≤ momentBound a (k+1) (fun t => Real.exp (-t)) t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := x))] with t ht s hst
    exact moment_bound a s t (k+1) _ ha hst (hx.trans_lt ht)
  have hd : ∀ᵐ t ∂volume.restrict (Ioi x), ∀ s ∈ Icc (a/2) (2*a),
      HasDerivAt (fun z => momentIntegrand z k (fun t => Real.exp (-t)) t)
        (momentIntegrand s (k+1) (fun t => Real.exp (-t)) t) s := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := x))] with t ht s _
    exact moment_integrand_deriv s t k _ (hx.trans_lt ht)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall fun s => hm s k)
    (upper_integrable a x k ha hx) (hm a (k+1)) hb (bound_integrable a x (k+1) ha hx) hd).2

theorem upper_moment_shape (a x : ℝ) (k : ℕ) (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (fun s => upperMoment s x k)
      (upperMoment a x (k+1)-psi a*upperMoment a x k) a :=
  normalized_deriv (upper_raw_shape a x k ha hx) (gamma_derivative_score a ha) (Real.Gamma_pos_of_pos ha).ne'

theorem upper_moment_zero (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) : upperMoment a x 0 = gammaQ a x := by
  unfold upperMoment upperRaw
  rw [gamma_q_tail a x ha hx]
  simp [momentIntegrand,gammaDensity]

theorem upper_shape_score (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    upperMoment a x 1-psi a*upperMoment a x 0 = -gammaShapeScore a x := by
  have h := upper_moment_shape a x 0 ha hx
  have he : (fun s => gammaQ s x) =ᶠ[𝓝 a] fun s => upperMoment s x 0 := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    exact (upper_moment_zero s x hs hx).symm
  exact (h.congr_of_eventuallyEq he).unique (gamma_q_shape_derivative a x ha hx)

theorem upper_shape_hessian (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    upperMoment a x 2-2*psi a*upperMoment a x 1+(psi a^2-trigamma a)*upperMoment a x 0 = -gammaShapeHessian a x := by
  have h := normalized_second (m0 := fun s => upperMoment s x 0) (m1 := fun s => upperMoment s x 1)
    (m2 := fun s => upperMoment s x 2) (score := psi) (upper_moment_shape a x 0 ha hx)
    (upper_moment_shape a x 1 ha hx) (trigamma_derivative a ha)
  have he : deriv (fun s => gammaQ s x) =ᶠ[𝓝 a] fun s => upperMoment s x 1-psi s*upperMoment s x 0 := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    rw [(gamma_q_shape_derivative s x hs hx).deriv,upper_shape_score s x hs hx]
  exact (h.congr_of_eventuallyEq he).unique (gamma_q_shape_second a x ha hx)

/-- For T >= 1, all log moments are nonnegative and log(t)^k <= t^k.
Thus the already verified gamma tail bound for shape a+k suffices. -/
theorem upper_raw_remainder (a T : ℝ) (k : ℕ) (ha : 0 < a) (hT : 1 ≤ T)
    (hcut : a+k-1 ≤ T/2) : 0 ≤ upperRaw a T k ∧ upperRaw a T k ≤ 2*gammaDensity (a+k) T := by
  have hTp : 0 < T := by linarith
  have hak : 0 < a+(k:ℝ) := by positivity
  have hi : IntegrableOn (gammaDensity (a+k)) (Ioi T) := by
    have h := Real.GammaIntegral_convergent hak
    have h' : IntegrableOn (gammaDensity (a+k)) (Ioi 0) := by
      change IntegrableOn (fun t : ℝ => t^(a+k-1)*Real.exp (-t)) (Ioi 0)
      simpa only [mul_comm] using h
    exact h'.mono_set (Ioi_subset_Ioi hTp.le)
  have hb := setIntegral_mono_on (upper_integrable a T k ha hTp.le) hi measurableSet_Ioi (fun t ht => by
    have ht' : 1 ≤ t := hT.trans (le_of_lt ht)
    have hp : 0 < t := by linarith
    have hl := Real.log_nonneg ht'
    have hlu : Real.log t ≤ t := (Real.log_le_sub_one_of_pos hp).trans (by linarith)
    unfold momentIntegrand gammaDensity
    calc
      _ ≤ t^(a-1)*t^k*Real.exp (-t) := by gcongr
      _ = _ := by rw [← Real.rpow_natCast t k, ← Real.rpow_add hp]; congr 2; ring)
  exact ⟨setIntegral_nonneg measurableSet_Ioi (fun t ht => by
    have ht' : 1 ≤ t := hT.trans (le_of_lt ht)
    unfold momentIntegrand
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (Real.log_nonneg ht') _)) (Real.exp_pos _).le),
    hb.trans (gamma_tail_remainder _ _ hak hTp hcut).2⟩

/-- Direct upper moments: integrate from x to T, then enclose the remainder
without subtracting nearly equal lower and complete moments. -/
def upperMomentFull (a x T : ℚ) (k depth n order : ℕ) : Option Bounds :=
  if 0 < a ∧ 0 ≤ x ∧ x ≤ T ∧ 1 ≤ T ∧ a+k-1 ≤ T/2 ∧ k ≤ 2 then do
    let mid := max 1 x
    let l ← splitIntegral (fun l r => gammaMomentCell a l r k order) depth x mid
    let r ← splitIntegral (fun l r => gammaMomentCell a l r k order) depth mid T
    let d ← gammaDensityFull (a+k) T order
    let g ← gammaFull a n order
    let v := add l r
    quotient ⟨v.lo,v.hi+2*d.hi⟩ g
  else none

theorem upper_moment_full_sound (a x T : ℚ) (k depth n order : ℕ) (v : Bounds)
    (h : upperMomentFull a x T k depth n order = some v) :
    0 < a ∧ 0 ≤ x ∧ k ≤ 2 ∧ v.encloses (upperMoment a x k) := by
  unfold upperMomentFull at h
  split at h
  next hx =>
    obtain ⟨ha,hx,hxT,hT,hcut,hk⟩ := hx
    let mid : ℚ := max 1 x
    have hl : x ≤ mid := le_max_right _ _
    have hr : mid ≤ T := max_le hT hxT
    rcases Option.bind_eq_some_iff.mp h with ⟨l,hleft,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨r,hright,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨d,hd,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨g,hg,h⟩
    let f := momentIntegrand (a:ℝ) k (fun t => Real.exp (-t))
    have hi (l r : ℚ) (h0 : 0 ≤ l) (hle : l ≤ r) : IntervalIntegrable f volume (l:ℝ) (r:ℝ) := by
      unfold f momentIntegrand
      apply (LogPowerMass.log_weight_integrable _ _ _ k (by exact_mod_cast ha) (by exact_mod_cast h0) (by exact_mod_cast hle)).mul_continuousOn
      fun_prop
    have he := split_integral_sound _ f x mid (fun l r v _ _ _ hh => gamma_moment_cell_sound a l r k order v hh)
      (fun l r h0 hle _ => hi l r (hx.trans h0) hle) depth x mid l le_rfl hl le_rfl hleft
    have hf := split_integral_sound _ f mid T (fun l r v _ _ _ hh => gamma_moment_cell_sound a l r k order v hh)
      (fun l r h0 hle _ => hi l r (hx.trans (hl.trans h0)) hle) depth mid T r le_rfl hr le_rfl hright
    have hs := add_sound l r _ _ he hf
    rw [intervalIntegral.integral_add_adjacent_intervals (hi x mid hx hl) (hi mid T (hx.trans hl) hr)] at hs
    have ht := upper_raw_remainder (a:ℝ) T k (by exact_mod_cast ha) (by exact_mod_cast hT) (by exact_mod_cast hcut)
    have hd' := gamma_density_full_sound _ _ _ _ hd
    push_cast at hd'
    have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (upper_integrable (a:ℝ) x k (by exact_mod_cast ha) (by exact_mod_cast hx)) (show (x:ℝ) ≤ T by exact_mod_cast hxT)
    change upperRaw (a:ℝ) x k - upperRaw (a:ℝ) T k = ∫ t in (x:ℝ)..(T:ℝ), f t at hsplit
    have hraw : (⟨(add l r).lo,(add l r).hi+2*d.hi⟩ : Bounds).encloses (upperRaw (a:ℝ) x k) := by
      unfold Bounds.encloses
      push_cast
      exact ⟨by linarith only [hs.1,ht.1,hsplit],by linarith only [hs.2,ht.2,hd'.2,hsplit]⟩
    exact ⟨ha,hx,hk,(quotient_sound _ _ _ _ _ hraw (gamma_full_sound _ _ _ _ hg).2 h).2⟩
  next _ => contradiction

end AxiomADResearch.UpperGammaMoments
