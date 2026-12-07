import JointMomentContinuity
import HigherPolygamma

namespace AxiomADResearch.GammaJointHessian
open JointMomentContinuity ShapeMomentCalculus IncompleteGammaShape IncompleteGammaCertificates GammaDerivativeCertificates
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 450000

/-- The derivative of the gamma shape score with respect to both active
    inputs, rather than only coordinatewise partials. -/
theorem gamma_score_joint_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasFDerivAt (fun p : ℝ × ℝ => gammaShapeScore p.1 p.2)
      (pairLin (gammaShapeHessian a x) (gammaPdf a x*(Real.log x-psi a))) (a,x) := by
  apply pair_derivative_of_partials gammaShapeScore gammaShapeHessian
    (fun s y => gammaPdf s y*(Real.log y-psi s)) a x
  · filter_upwards [positive_pair_near a x ha hx] with q hq
    have he : (fun s => gammaShapeScore s q.2) =ᶠ[𝓝 q.1] deriv (fun s => gammaP s q.2) := by
      filter_upwards [Ioi_mem_nhds hq.1] with s hs
      exact (gamma_p_shape_derivative s q.2 hs hq.2.le).deriv.symm
    exact (gamma_p_shape_second q.1 q.2 hq.1 hq.2.le).congr_of_eventuallyEq he
  · filter_upwards [positive_pair_near a x ha hx] with q hq
    have he : gammaShapeScore q.1 =ᶠ[𝓝 q.2] (fun y => deriv (fun s => gammaP s y) q.1) := by
      filter_upwards [Ioi_mem_nhds hq.2] with y hy
      exact (gamma_p_shape_derivative q.1 y hq.1 hy.le).deriv.symm
    exact (gamma_p_shape_threshold q.1 q.2 hq.1 hq.2).congr_of_eventuallyEq he
  · have hpsi : ContinuousAt (fun p : ℝ × ℝ => psi p.1) (a,x) := ContinuousAt.comp (g := psi) (f := Prod.fst) (trigamma_derivative a ha).continuousAt continuousAt_fst
    have htri : ContinuousAt trigamma a := (HigherPolygamma.power_series_derivative 2 a (by decide) ha).continuousAt
    have ht : ContinuousAt (fun p : ℝ × ℝ => trigamma p.1) (a,x) := ContinuousAt.comp (g := trigamma) (f := Prod.fst) htri continuousAt_fst
    change ContinuousAt (fun p : ℝ × ℝ => gammaMoment p.1 p.2 2-2*psi p.1*gammaMoment p.1 p.2 1+(psi p.1^2-trigamma p.1)*gammaMoment p.1 p.2 0) (a,x)
    exact ((gamma_moment_joint_continuous a x 2 ha hx).sub
      ((continuousAt_const.mul hpsi).mul (gamma_moment_joint_continuous a x 1 ha hx))).add
      (((hpsi.pow 2).sub ht).mul (gamma_moment_joint_continuous a x 0 ha hx))
  · have hl : ContinuousAt (fun p : ℝ × ℝ => Real.log p.2) (a,x) := ContinuousAt.comp (g := Real.log) (f := Prod.snd) (Real.continuousAt_log hx.ne') continuousAt_snd
    have hp : ContinuousAt (fun p : ℝ × ℝ => psi p.1) (a,x) := ContinuousAt.comp (g := psi) (f := Prod.fst) (trigamma_derivative a ha).continuousAt continuousAt_fst
    exact (gamma_pdf_joint_continuous a x ha hx).mul (hl.sub hp)

theorem gamma_pdf_joint_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasFDerivAt (fun p : ℝ × ℝ => gammaPdf p.1 p.2)
      (pairLin (gammaPdf a x*(Real.log x-psi a)) (gammaPdf a x*((a-1)/x-1))) (a,x) := by
  apply pair_derivative_of_partials gammaPdf (fun s y => gammaPdf s y*(Real.log y-psi s))
    (fun s y => gammaPdf s y*((s-1)/y-1)) a x
  · exact (positive_pair_near a x ha hx).mono fun q h => gamma_pdf_shape_derivative _ _ h.1 h.2
  · filter_upwards [positive_pair_near a x ha hx] with q hq
    have hd := (gamma_density_derivative q.1 q.2 hq.2).div_const (Real.Gamma q.1)
    convert hd using 1
    · rfl
    · unfold gammaPdf; ring
  · have hl : ContinuousAt (fun p : ℝ × ℝ => Real.log p.2) (a,x) := ContinuousAt.comp (g := Real.log) (f := Prod.snd) (Real.continuousAt_log hx.ne') continuousAt_snd
    have hp : ContinuousAt (fun p : ℝ × ℝ => psi p.1) (a,x) := ContinuousAt.comp (g := psi) (f := Prod.fst) (trigamma_derivative a ha).continuousAt continuousAt_fst
    exact (gamma_pdf_joint_continuous a x ha hx).mul (hl.sub hp)
  · have hf : ContinuousAt (fun p : ℝ × ℝ => (p.1-1)/p.2-1) (a,x) :=
      ((continuousAt_fst.sub continuousAt_const).div continuousAt_snd hx.ne').sub continuousAt_const
    exact (gamma_pdf_joint_continuous a x ha hx).mul hf

/-- The two actual gradient coordinates extracted from the Frechet derivative. -/
noncomputable def pairGradient (f : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ f p (1,0), fderiv ℝ f p (0,1))

theorem gamma_gradient_eq (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    pairGradient (fun p => gammaP p.1 p.2) (a,x) = (gammaShapeScore a x,gammaPdf a x) := by
  rw [pairGradient,(gamma_p_joint_derivative a x ha hx).fderiv]
  simp [pair_lin_apply]

noncomputable def pairHessian (aa ax xx : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (pairLin aa ax).prod (pairLin ax xx)

theorem pair_hessian_apply (aa ax xx : ℝ) (v : ℝ × ℝ) :
    pairHessian aa ax xx v = (aa*v.1+ax*v.2,ax*v.1+xx*v.2) := by
  simp [pairHessian,pair_lin_apply]

theorem gamma_gradient_joint_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasFDerivAt (pairGradient (fun p => gammaP p.1 p.2))
      (pairHessian (gammaShapeHessian a x) (gammaPdf a x*(Real.log x-psi a))
        (gammaPdf a x*((a-1)/x-1))) (a,x) := by
  have hd := (gamma_score_joint_derivative a x ha hx).prodMk (gamma_pdf_joint_derivative a x ha hx)
  apply hd.congr_of_eventuallyEq
  filter_upwards [positive_pair_near a x ha hx] with q hq
  exact gamma_gradient_eq q.1 q.2 hq.1 hq.2

end AxiomADResearch.GammaJointHessian
