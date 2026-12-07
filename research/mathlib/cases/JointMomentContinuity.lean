import IncompleteGammaShape
import IncompleteBetaShape
import Mathlib.Analysis.Calculus.FDeriv.Partial

namespace AxiomADResearch.JointMomentContinuity
open ShapeMomentCalculus IncompleteGammaShape IncompleteBetaShape
open IncompleteGammaCertificates IncompleteBetaCertificates GammaDerivativeCertificates
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2500000

/-- Moving a finite upper integration limit is compatible with dominated
    convergence. The discontinuity of the cutoff at the limit is a null
    singleton, not a continuity assumption at the singular lower endpoint. -/
theorem moving_integral_continuous {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    (F : E → ℝ → ℝ) (u : E → ℝ) (p : E) (C : ℝ) (B : ℝ → ℝ)
    (hu : ContinuousAt u p) (h0 : 0 < u p) (hC : u p < C)
    (hm : ∀ q, Measurable (F q))
    (hB : IntervalIntegrable B volume 0 C)
    (hdom : ∀ᶠ q in 𝓝 p, ∀ t ∈ Ioc 0 C, ‖F q t‖ ≤ B t)
    (hc : ∀ t ∈ Ioc 0 C, ContinuousAt (fun q => F q t) p) :
    ContinuousAt (fun q => ∫ t in 0..u q, F q t) p := by
  have hCp : 0 ≤ C := h0.le.trans hC.le
  have hnear : ∀ᶠ q in 𝓝 p, 0 < u q ∧ u q < C :=
    (continuousAt_const.eventually_lt hu h0).and (hu.eventually_lt continuousAt_const hC)
  let G : E → ℝ → ℝ := fun q => (Iic (u q)).indicator (F q)
  have he : (fun q => ∫ t in 0..C, G q t) =ᶠ[𝓝 p] (fun q => ∫ t in 0..u q, F q t) := by
    filter_upwards [hnear] with q hq
    have hi : Ioc 0 C ∩ Iic (u q) = Ioc 0 (u q) := by
      ext t
      simp only [mem_inter_iff,mem_Iic,mem_Ioc]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,h.2.trans hq.2.le⟩,h.2⟩
    simp only [G,intervalIntegral.integral_of_le hCp,intervalIntegral.integral_of_le hq.1.le,
      setIntegral_indicator measurableSet_Iic,hi]
  apply ContinuousAt.congr_of_eventuallyEq _ he.symm
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := B)
  · exact Eventually.of_forall fun q => ((hm q).indicator measurableSet_Iic).aestronglyMeasurable
  · filter_upwards [hdom] with q hq
    apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le hCp] at ht
    by_cases h : t ≤ u q
    · simpa [G,Set.indicator_of_mem (show t ∈ Iic (u q) from h)] using hq t ht
    · have hbn : 0 ≤ B t := (norm_nonneg _).trans (hq t ht)
      simpa [G,Set.indicator_of_notMem (show t ∉ Iic (u q) from h)] using hbn
  · exact hB
  · filter_upwards [volume.ae_ne (u p)] with t hne
    intro ht
    rw [uIoc_of_le hCp] at ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hn := continuousAt_const.eventually_lt hu hlt
      apply (hc t ht).congr_of_eventuallyEq
      filter_upwards [hn] with q hq
      simp [G,Set.indicator_of_mem (show t ∈ Iic (u q) from hq.le)]
    · have hn := hu.eventually_lt continuousAt_const hgt
      apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hn] with q hq
      simp [G,Set.indicator_of_notMem (show t ∉ Iic (u q) from not_le.mpr hq)]

/-- Every gamma log moment is jointly continuous in shape and threshold. -/
theorem gamma_raw_joint_continuous (a x : ℝ) (k : ℕ) (ha : 0 < a) (hx : 0 < x) :
    ContinuousAt (fun p : ℝ × ℝ => moment p.1 p.2 k (fun t => Real.exp (-t))) (a,x) := by
  let w : ℝ → ℝ := fun t => Real.exp (-t)
  apply moving_integral_continuous (F := fun p : ℝ × ℝ => momentIntegrand p.1 k w)
    (u := Prod.snd) (p := (a,x)) (C := x+1) (B := momentBound a k w)
    continuousAt_snd hx (by simp) (fun q => by unfold momentIntegrand w; fun_prop)
    (moment_bound_integrable a (x+1) k w ha (by linarith) (by unfold w; fun_prop))
  · have hn : ∀ᶠ q : ℝ × ℝ in 𝓝 (a,x), q.1 ∈ Icc (a/2) (2*a) :=
      continuousAt_fst.eventually (Icc_mem_nhds (by linarith : a/2 < a) (by linarith : a < 2*a))
    filter_upwards [hn] with q hq
    intro t ht
    exact moment_bound a q.1 t k w ha hq ht.1
  · intro t ht
    unfold momentIntegrand
    exact ((continuousAt_const (y := t)).rpow (continuousAt_fst.sub continuousAt_const)
      (Or.inl ht.1.ne')).mul continuousAt_const |>.mul continuousAt_const

theorem gamma_moment_joint_continuous (a x : ℝ) (k : ℕ) (ha : 0 < a) (hx : 0 < x) :
    ContinuousAt (fun p : ℝ × ℝ => gammaMoment p.1 p.2 k) (a,x) := by
  exact (gamma_raw_joint_continuous a x k ha hx).div
    (ContinuousAt.comp (g := Real.Gamma) (f := Prod.fst) (Real.hasDerivAt_Gamma_of_pos ha).continuousAt continuousAt_fst)
    (Real.Gamma_pos_of_pos ha).ne'

theorem gamma_score_joint_continuous (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    ContinuousAt (fun p : ℝ × ℝ => gammaShapeScore p.1 p.2) (a,x) := by
  exact (gamma_moment_joint_continuous a x 1 ha hx).sub
    (((trigamma_derivative a ha).continuousAt.comp continuousAt_fst).mul (gamma_moment_joint_continuous a x 0 ha hx))

theorem gamma_pdf_joint_continuous (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    ContinuousAt (fun p : ℝ × ℝ => gammaPdf p.1 p.2) (a,x) := by
  unfold gammaPdf gammaDensity
  exact ((continuousAt_snd.rpow (continuousAt_fst.sub continuousAt_const) (Or.inl hx.ne')).mul
    (Real.continuous_exp.continuousAt.comp continuousAt_snd.neg)).div
    (ContinuousAt.comp (g := Real.Gamma) (f := Prod.fst) (Real.hasDerivAt_Gamma_of_pos ha).continuousAt continuousAt_fst) (Real.Gamma_pos_of_pos ha).ne'

/-- Linear map represented by the two coordinate gradients. -/
noncomputable def pairLin (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ a).coprod (ContinuousLinearMap.toSpanSingleton ℝ b)

theorem pair_lin_apply (a b : ℝ) (v : ℝ × ℝ) : pairLin a b v = a*v.1+b*v.2 := by
  simp [pairLin,mul_comm]

theorem pair_derivative_of_partials (f d1 d2 : ℝ → ℝ → ℝ) (a x : ℝ)
    (h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (a,x), HasDerivAt (fun z => f z q.2) (d1 q.1 q.2) q.1)
    (h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (a,x), HasDerivAt (f q.1) (d2 q.1 q.2) q.2)
    (c1 : ContinuousAt (fun p : ℝ × ℝ => d1 p.1 p.2) (a,x))
    (c2 : ContinuousAt (fun p : ℝ × ℝ => d2 p.1 p.2) (a,x)) :
    HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) (pairLin (d1 a x) (d2 a x)) (a,x) := by
  have h1' := h1.mono fun _ h => h.hasFDerivAt
  have h2' := h2.mono fun _ h => h.hasFDerivAt
  have c1' : ContinuousAt (fun p : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (d1 p.1 p.2)) (a,x) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp c1
  have c2' : ContinuousAt (fun p : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (d2 p.1 p.2)) (a,x) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp c2
  exact (hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (d1 a b))
    (f₂ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (d2 a b)) h1' h2' c1' c2').hasFDerivAt

theorem positive_pair_near (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (a,x), 0 < q.1 ∧ 0 < q.2 :=
  (continuousAt_const.eventually_lt continuousAt_fst ha).and (continuousAt_const.eventually_lt continuousAt_snd hx)

/-- The incomplete gamma function is jointly Frechet differentiable. -/
theorem gamma_p_joint_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasFDerivAt (fun p : ℝ × ℝ => gammaP p.1 p.2)
      (pairLin (gammaShapeScore a x) (gammaPdf a x)) (a,x) := by
  apply pair_derivative_of_partials gammaP gammaShapeScore gammaPdf a x
  · exact (positive_pair_near a x ha hx).mono fun q h => gamma_p_shape_derivative _ _ h.1 h.2.le
  · exact (positive_pair_near a x ha hx).mono fun q h => gamma_p_x_derivative _ _ h.1 h.2
  · exact gamma_score_joint_continuous a x ha hx
  · exact gamma_pdf_joint_continuous a x ha hx

theorem gamma_q_joint_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasFDerivAt (fun p : ℝ × ℝ => gammaQ p.1 p.2)
      (-pairLin (gammaShapeScore a x) (gammaPdf a x)) (a,x) :=
  (gamma_p_joint_derivative a x ha hx).const_sub 1

end AxiomADResearch.JointMomentContinuity
