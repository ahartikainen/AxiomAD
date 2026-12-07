import IncompleteBetaCertificates
import ShapeMomentCalculus
import NormalizedShapeMoments

namespace AxiomADResearch.IncompleteBetaShape
open ShapeMomentCalculus NormalizedShapeMoments IncompleteBetaCertificates
open GammaDerivativeCertificates Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 3000000

noncomputable def betaWeight (b : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (1-t)^(b-1)*(Real.log (1-t))^j

noncomputable def betaRawMoment (a b x : ℝ) (i j : ℕ) : ℝ :=
  moment a x i (betaWeight b j)

noncomputable def betaMoment (a b x : ℝ) (i j : ℕ) : ℝ := betaRawMoment a b x i j/betaNorm a b

noncomputable def betaPdf (a b x : ℝ) : ℝ := betaDensity a b x/betaNorm a b

noncomputable def scoreA (a b : ℝ) : ℝ := psi a-psi (a+b)
noncomputable def scoreB (a b : ℝ) : ℝ := psi b-psi (a+b)

theorem weight_cont_at (b : ℝ) (j : ℕ) (t : ℝ) (ht : t < 1) : ContinuousAt (betaWeight b j) t := by
  have hn : 1-t ≠ 0 := by linarith
  unfold betaWeight
  have hc : ContinuousAt (fun z : ℝ => 1-z) t := by fun_prop
  exact (hc.rpow_const (Or.inl hn)).mul (((Real.continuousAt_log hn).comp hc).pow j)

theorem weight_cont_on (b x : ℝ) (j : ℕ) (hx : x < 1) : ContinuousOn (betaWeight b j) (Icc 0 x) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  exact weight_cont_at b j t (ht.2.trans_lt hx)

theorem weight_measurable (b : ℝ) (j : ℕ) : Measurable (betaWeight b j) := by
  unfold betaWeight; fun_prop

theorem beta_raw_shape_a (a b x : ℝ) (i j : ℕ) (ha : 0 < a) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (fun z => betaRawMoment z b x i j) (betaRawMoment a b x (i+1) j) a :=
  moment_shape_deriv a x i _ ha hx (weight_cont_on b x j h1) (weight_measurable b j)

/-- The non-singular right-hand factor has an integrable uniform bound for
    variations of its shape. The left power/log singularity is handled by
    the same proved domination as the left shape derivative. -/
theorem beta_raw_shape_b (a b x : ℝ) (i j : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (fun z => betaRawMoment a z x i j) (betaRawMoment a b x i (j+1)) b := by
  let w : ℝ → ℝ := fun t => momentBound b (j+1) (fun _ => 1) (1-t)
  have hw : ContinuousOn w (Icc 0 x) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have hn : 1-t ≠ 0 := by linarith [ht.2]
    have hc : ContinuousAt (fun z : ℝ => 1-z) t := by fun_prop
    dsimp [w,momentBound]
    exact (continuousAt_const.mul ((hc.rpow_const (Or.inl hn)).add (hc.rpow_const (Or.inl hn)))).mul continuousAt_const
  have hm (s : ℝ) (k : ℕ) : AEStronglyMeasurable (momentIntegrand a i (betaWeight s k)) (volume.restrict (uIoc 0 x)) := by
    apply Measurable.aestronglyMeasurable
    unfold momentIntegrand betaWeight
    fun_prop
  have hs : Icc (b/2) (2*b) ∈ 𝓝 b := Icc_mem_nhds (by linarith) (by linarith)
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc 0 x → ∀ s ∈ Icc (b/2) (2*b),
      ‖momentIntegrand a i (betaWeight s (j+1)) t‖ ≤ momentBound a i w t := by
    apply Eventually.of_forall
    intro t ht s hst
    rw [uIoc_of_le hx] at ht
    have ht' : 0 < 1-t := by linarith [ht.2]
    have h := power_log_bound b s (1-t) (j+1) hb hst ht'
    have hw' : |betaWeight s (j+1) t| ≤ w t := by
      simpa only [betaWeight,abs_mul,abs_pow,abs_of_nonneg (Real.rpow_nonneg ht'.le _),w,momentBound,abs_one,mul_one] using h
    unfold momentIntegrand momentBound
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul (power_log_bound a a t i ha ⟨by linarith,by linarith⟩ ht.1)
      (hw'.trans (le_abs_self _)) (abs_nonneg _) (mul_nonneg (pow_nonneg (by positivity) _) (add_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _)))
  have hd : ∀ᵐ t ∂volume, t ∈ uIoc 0 x → ∀ s ∈ Icc (b/2) (2*b),
      HasDerivAt (fun z => momentIntegrand a i (betaWeight z j) t)
        (momentIntegrand a i (betaWeight s (j+1)) t) s := by
    apply Eventually.of_forall
    intro t ht s _
    rw [uIoc_of_le hx] at ht
    have h := (moment_integrand_deriv s (1-t) j (fun _ => 1) (by linarith [ht.2])).const_mul (t^(a-1)*Real.log t^i)
    simpa [momentIntegrand,betaWeight] using h
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun s => hm s j)
    (moment_integrable a x i _ ha hx (weight_cont_on b x j h1) (weight_measurable b j))
    (hm b (j+1)) hbound (moment_bound_integrable a x i w ha hx hw) hd).2

theorem beta_normalizer_a (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun z => betaNorm z b) (betaNorm a b*scoreA a b) a := by
  have hc := (gamma_derivative_score (a+b) (by positivity)).comp a ((hasDerivAt_id a).add_const b)
  have h := ((gamma_derivative_score a ha).mul_const (Real.Gamma b)).div hc (Real.Gamma_pos_of_pos (by positivity : 0 < a+b)).ne'
  convert h using 1
  · rfl
  · simp [betaNorm,scoreA,id_eq]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < a+b)).ne']

theorem beta_normalizer_b (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (betaNorm a) (betaNorm a b*scoreB a b) b := by
  have h := beta_normalizer_a b a hb ha
  have he : (fun z => betaNorm z a) = betaNorm a := by
    funext z; simp [betaNorm,mul_comm,add_comm]
  rw [he] at h
  simpa [betaNorm,scoreA,scoreB,mul_comm,add_comm] using h

theorem beta_moment_a (a b x : ℝ) (i j : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (fun z => betaMoment z b x i j)
      (betaMoment a b x (i+1) j-scoreA a b*betaMoment a b x i j) a :=
  normalized_deriv (beta_raw_shape_a a b x i j ha hx h1) (beta_normalizer_a a b ha hb) (beta_norm_pos a b ha hb).ne'

theorem beta_moment_b (a b x : ℝ) (i j : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (fun z => betaMoment a z x i j)
      (betaMoment a b x i (j+1)-scoreB a b*betaMoment a b x i j) b :=
  normalized_deriv (beta_raw_shape_b a b x i j ha hb hx h1) (beta_normalizer_b a b ha hb) (beta_norm_pos a b ha hb).ne'

theorem beta_moment_threshold (a b x : ℝ) (i j : ℕ) (ha : 0 < a) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun y => betaMoment a b y i j) (betaPdf a b x*Real.log x^i*Real.log (1-x)^j) x := by
  have h := (moment_threshold_deriv a x i _ ha hx (weight_cont_on b x j h1) (weight_cont_at b j x h1) (weight_measurable b j)).div_const (betaNorm a b)
  convert h using 1
  · rfl
  · unfold betaPdf betaDensity momentIntegrand betaWeight; ring

theorem beta_moment_zero (a b x : ℝ) : betaMoment a b x 0 0 = betaI a b x := by
  simp [betaMoment,betaRawMoment,moment,momentIntegrand,betaWeight,betaI,betaDensity]

noncomputable def shapeA (a b x : ℝ) : ℝ := betaMoment a b x 1 0-scoreA a b*betaMoment a b x 0 0
noncomputable def shapeB (a b x : ℝ) : ℝ := betaMoment a b x 0 1-scoreB a b*betaMoment a b x 0 0
noncomputable def shapeAA (a b x : ℝ) : ℝ := betaMoment a b x 2 0-2*scoreA a b*betaMoment a b x 1 0+
  (scoreA a b^2-trigamma a+trigamma (a+b))*betaMoment a b x 0 0
noncomputable def shapeBB (a b x : ℝ) : ℝ := betaMoment a b x 0 2-2*scoreB a b*betaMoment a b x 0 1+
  (scoreB a b^2-trigamma b+trigamma (a+b))*betaMoment a b x 0 0
noncomputable def shapeAB (a b x : ℝ) : ℝ := betaMoment a b x 1 1-scoreA a b*betaMoment a b x 0 1-
  scoreB a b*betaMoment a b x 1 0+(scoreA a b*scoreB a b+trigamma (a+b))*betaMoment a b x 0 0

theorem score_aa (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun z => scoreA z b) (trigamma a-trigamma (a+b)) a := by
  have h := (trigamma_derivative (a+b) (by positivity)).comp a ((hasDerivAt_id a).add_const b)
  convert (trigamma_derivative a ha).sub h using 1
  · rfl
  · ring

theorem beta_i_shape_a (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (fun z => betaI z b x) (shapeA a b x) a := by
  simpa only [beta_moment_zero,shapeA,Nat.zero_add] using beta_moment_a a b x 0 0 ha hb hx h1

theorem beta_i_shape_aa (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (deriv (fun z => betaI z b x)) (shapeAA a b x) a := by
  have h := normalized_second (m0 := fun z => betaMoment z b x 0 0)
    (m1 := fun z => betaMoment z b x 1 0) (m2 := fun z => betaMoment z b x 2 0)
    (score := fun z => scoreA z b) (beta_moment_a a b x 0 0 ha hb hx h1)
    (beta_moment_a a b x 1 0 ha hb hx h1) (score_aa a b ha hb)
  have he : (fun z => shapeA z b x) =ᶠ[𝓝 a] deriv (fun z => betaI z b x) := by
    filter_upwards [Ioi_mem_nhds ha] with z hz
    exact (beta_i_shape_a z b x hz hb hx h1).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  convert h using 1
  · rfl
  · unfold shapeAA; ring

theorem beta_i_shape_a_threshold (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun y => deriv (fun z => betaI z b y) a)
      (betaPdf a b x*(Real.log x-scoreA a b)) x := by
  have h := (beta_moment_threshold a b x 1 0 ha hx h1).sub
    ((beta_moment_threshold a b x 0 0 ha hx h1).const_mul (scoreA a b))
  have he : (fun y => shapeA a b y) =ᶠ[𝓝 x] (fun y => deriv (fun z => betaI z b y) a) := by
    filter_upwards [Ioo_mem_nhds hx h1] with y hy
    exact (beta_i_shape_a a b y ha hb hy.1.le hy.2).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  convert h using 1
  · rfl
  · simp; ring

theorem beta_pdf_shape_a (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (_h1 : x < 1) :
    HasDerivAt (fun z => betaPdf z b x)
      (betaPdf a b x*(Real.log x-scoreA a b)) a := by
  have h := normalized_deriv ((((hasDerivAt_id a).sub_const 1).const_rpow hx).mul_const ((1-x)^(b-1)))
    (beta_normalizer_a a b ha hb) (beta_norm_pos a b ha hb).ne'
  convert h using 1
  · rfl
  · simp [betaPdf,betaDensity,id_eq]; ring

theorem beta_i_threshold_shape_a (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun z => deriv (betaI z b) x)
      (betaPdf a b x*(Real.log x-scoreA a b)) a := by
  have he : (fun z => betaPdf z b x) =ᶠ[𝓝 a] (fun z => deriv (betaI z b) x) := by
    filter_upwards [Ioi_mem_nhds ha] with z hz
    exact (beta_i_x_derivative z b x hz hx h1).deriv.symm
  exact (beta_pdf_shape_a a b x ha hb hx h1).congr_of_eventuallyEq he.symm

theorem score_bb (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun z => scoreB a z) (trigamma b-trigamma (a+b)) b := by
  have h := (trigamma_derivative (a+b) (by positivity)).comp b ((hasDerivAt_id b).const_add a)
  convert (trigamma_derivative b hb).sub h using 1
  · rfl
  · ring

theorem beta_i_shape_b (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (fun z => betaI a z x) (shapeB a b x) b := by
  simpa only [beta_moment_zero,shapeB,Nat.zero_add] using beta_moment_b a b x 0 0 ha hb hx h1

theorem beta_i_shape_bb (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (deriv (fun z => betaI a z x)) (shapeBB a b x) b := by
  have h := normalized_second (m0 := fun z => betaMoment a z x 0 0)
    (m1 := fun z => betaMoment a z x 0 1) (m2 := fun z => betaMoment a z x 0 2)
    (score := fun z => scoreB a z) (beta_moment_b a b x 0 0 ha hb hx h1)
    (beta_moment_b a b x 0 1 ha hb hx h1) (score_bb a b ha hb)
  have he : (fun z => shapeB a z x) =ᶠ[𝓝 b] deriv (fun z => betaI a z x) := by
    filter_upwards [Ioi_mem_nhds hb] with z hz
    exact (beta_i_shape_b a z x ha hz hx h1).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  convert h using 1
  · rfl
  · unfold shapeBB; ring

theorem beta_i_shape_b_threshold (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun y => deriv (fun z => betaI a z y) b)
      (betaPdf a b x*(Real.log (1-x)-scoreB a b)) x := by
  have h := (beta_moment_threshold a b x 0 1 ha hx h1).sub
    ((beta_moment_threshold a b x 0 0 ha hx h1).const_mul (scoreB a b))
  have he : (fun y => shapeB a b y) =ᶠ[𝓝 x] (fun y => deriv (fun z => betaI a z y) b) := by
    filter_upwards [Ioo_mem_nhds hx h1] with y hy
    exact (beta_i_shape_b a b y ha hb hy.1.le hy.2).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  convert h using 1
  · rfl
  · simp; ring

theorem beta_pdf_shape_b (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (_hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun z => betaPdf a z x)
      (betaPdf a b x*(Real.log (1-x)-scoreB a b)) b := by
  have h := normalized_deriv ((((hasDerivAt_id b).sub_const 1).const_rpow (by linarith : 0 < 1-x)).const_mul (x^(a-1)))
    (beta_normalizer_b a b ha hb) (beta_norm_pos a b ha hb).ne'
  convert h using 1
  · rfl
  · simp [betaPdf,betaDensity,id_eq]; ring

theorem beta_i_threshold_shape_b (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun z => deriv (betaI a z) x)
      (betaPdf a b x*(Real.log (1-x)-scoreB a b)) b := by
  have he : (fun z => betaPdf a z x) =ᶠ[𝓝 b] (fun z => deriv (betaI a z) x) := by
    filter_upwards [Ioi_mem_nhds hb] with z hz
    exact (beta_i_x_derivative a z x ha hx h1).deriv.symm
  exact (beta_pdf_shape_b a b x ha hb hx h1).congr_of_eventuallyEq he.symm

theorem score_ab (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun z => scoreA a z) (-trigamma (a+b)) b := by
  have h := (trigamma_derivative (a+b) (by positivity)).comp b ((hasDerivAt_id b).const_add a)
  simpa [scoreA,id_eq] using h.const_sub (psi a)

theorem beta_i_shape_ab (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (fun z => deriv (fun t => betaI t z x) a) (shapeAB a b x) b := by
  have h := (beta_moment_b a b x 1 0 ha hb hx h1).sub
    ((score_ab a b ha hb).mul (beta_moment_b a b x 0 0 ha hb hx h1))
  have he : (fun z => shapeA a z x) =ᶠ[𝓝 b] (fun z => deriv (fun t => betaI t z x) a) := by
    filter_upwards [Ioi_mem_nhds hb] with z hz
    exact (beta_i_shape_a a z x ha hz hx h1).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  convert h using 1
  · rfl
  · unfold shapeAB; ring

theorem score_ba (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun z => scoreB z b) (-trigamma (a+b)) a := by
  have h := (trigamma_derivative (a+b) (by positivity)).comp a ((hasDerivAt_id a).add_const b)
  simpa [scoreB,id_eq] using h.const_sub (psi b)

theorem beta_i_shape_ba (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (fun z => deriv (fun t => betaI z t x) b) (shapeAB a b x) a := by
  have h := (beta_moment_a a b x 0 1 ha hb hx h1).sub
    ((score_ba a b ha hb).mul (beta_moment_a a b x 0 0 ha hb hx h1))
  have he : (fun z => shapeB z b x) =ᶠ[𝓝 a] (fun z => deriv (fun t => betaI z t x) b) := by
    filter_upwards [Ioi_mem_nhds ha] with z hz
    exact (beta_i_shape_b z b x hz hb hx h1).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  convert h using 1
  · rfl
  · unfold shapeAB; ring

end AxiomADResearch.IncompleteBetaShape
