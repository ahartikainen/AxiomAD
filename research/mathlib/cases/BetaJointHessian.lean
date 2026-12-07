import BetaJointDerivative
import HigherPolygamma

namespace AxiomADResearch.BetaJointHessian
open BetaJointDerivative JointMomentContinuity IncompleteBetaShape IncompleteBetaCertificates GammaDerivativeCertificates
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def ax (a b x : ℝ) : ℝ := betaPdf a b x*(Real.log x-scoreA a b)
noncomputable def bx (a b x : ℝ) : ℝ := betaPdf a b x*(Real.log (1-x)-scoreB a b)
noncomputable def xx (a b x : ℝ) : ℝ := betaPdf a b x*((a-1)/x-(b-1)/(1-x))

theorem trigamma_joint_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => trigamma q.1) p ∧
    ContinuousAt (fun q : Point => trigamma q.2.1) p ∧
    ContinuousAt (fun q : Point => trigamma (q.1+q.2.1)) p := by
  have ha : ContinuousAt (fun q : Point => q.1) p := continuousAt_fst
  have hb : ContinuousAt (fun q : Point => q.2.1) p := continuousAt_fst.comp continuousAt_snd
  exact ⟨ContinuousAt.comp (g := trigamma) (HigherPolygamma.power_series_derivative 2 p.1 (by decide) h.1).continuousAt ha,
    ContinuousAt.comp (g := trigamma) (HigherPolygamma.power_series_derivative 2 p.2.1 (by decide) h.2.1).continuousAt hb,
    ContinuousAt.comp (g := trigamma) (HigherPolygamma.power_series_derivative 2 (p.1+p.2.1) (by decide) (add_pos h.1 h.2.1)).continuousAt (ha.add hb)⟩

theorem aa_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => shapeAA q.1 q.2.1 q.2.2) p := by
  have hs := beta_score_a_joint_continuous p h
  obtain ⟨hta,htb,htab⟩ := trigamma_joint_continuous p h
  exact ((beta_moment_joint_continuous _ _ _ 2 0 h).sub
    ((continuousAt_const.mul hs).mul (beta_moment_joint_continuous _ _ _ 1 0 h))).add
    ((((hs.pow 2).sub hta).add htab).mul (beta_moment_joint_continuous _ _ _ 0 0 h))

theorem bb_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => shapeBB q.1 q.2.1 q.2.2) p := by
  have hs := beta_score_b_joint_continuous p h
  obtain ⟨hta,htb,htab⟩ := trigamma_joint_continuous p h
  exact ((beta_moment_joint_continuous _ _ _ 0 2 h).sub
    ((continuousAt_const.mul hs).mul (beta_moment_joint_continuous _ _ _ 0 1 h))).add
    ((((hs.pow 2).sub htb).add htab).mul (beta_moment_joint_continuous _ _ _ 0 0 h))

theorem ab_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => shapeAB q.1 q.2.1 q.2.2) p := by
  have ha := beta_score_a_joint_continuous p h
  have hb := beta_score_b_joint_continuous p h
  obtain ⟨_,_,htab⟩ := trigamma_joint_continuous p h
  exact (((beta_moment_joint_continuous _ _ _ 1 1 h).sub
    (ha.mul (beta_moment_joint_continuous _ _ _ 0 1 h))).sub
    (hb.mul (beta_moment_joint_continuous _ _ _ 1 0 h))).add
    (((ha.mul hb).add htab).mul (beta_moment_joint_continuous _ _ _ 0 0 h))

theorem ax_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => ax q.1 q.2.1 q.2.2) p := by
  have hx : ContinuousAt (fun q : Point => q.2.2) p := continuousAt_snd.comp continuousAt_snd
  exact (beta_pdf_joint_continuous _ _ _ h).mul
    ((ContinuousAt.comp (g := Real.log) (f := fun q : Point => q.2.2) (Real.continuousAt_log h.2.2.1.ne') hx).sub (beta_score_a_joint_continuous p h))

theorem bx_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => bx q.1 q.2.1 q.2.2) p := by
  have hx : ContinuousAt (fun q : Point => q.2.2) p := continuousAt_snd.comp continuousAt_snd
  have hcx : ContinuousAt (fun q : Point => 1-q.2.2) p := continuousAt_const.sub hx
  have hl : ContinuousAt (fun q : Point => Real.log (1-q.2.2)) p := ContinuousAt.comp (g := Real.log) (f := fun q : Point => 1-q.2.2) (Real.continuousAt_log (by linarith [h.2.2.2] : 1-p.2.2 ≠ 0)) hcx
  exact (beta_pdf_joint_continuous _ _ _ h).mul (hl.sub (beta_score_b_joint_continuous p h))

theorem xx_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => xx q.1 q.2.1 q.2.2) p := by
  have ha : ContinuousAt (fun q : Point => q.1) p := continuousAt_fst
  have hb : ContinuousAt (fun q : Point => q.2.1) p := continuousAt_fst.comp continuousAt_snd
  have hx : ContinuousAt (fun q : Point => q.2.2) p := continuousAt_snd.comp continuousAt_snd
  exact (beta_pdf_joint_continuous _ _ _ h).mul
    (((ha.sub continuousAt_const).div hx h.2.2.1.ne').sub
      ((hb.sub continuousAt_const).div (continuousAt_const.sub hx) (by linarith [h.2.2.2])))

theorem shape_a_a_derivative (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun z => shapeA z b x) (shapeAA a b x) a := by
  have he : (fun z => shapeA z b x) =ᶠ[𝓝 a] (fun z => deriv (fun t => betaI t b x) z) := by
    filter_upwards [Ioi_mem_nhds ha] with z hz
    exact (beta_i_shape_a z b x hz hb hx.le h1).deriv.symm
  exact (beta_i_shape_aa a b x ha hb hx.le h1).congr_of_eventuallyEq he

theorem shape_a_b_derivative (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun z => shapeA a z x) (shapeAB a b x) b := by
  have he : (fun z => shapeA a z x) =ᶠ[𝓝 b] (fun z => deriv (fun t => betaI t z x) a) := by
    filter_upwards [Ioi_mem_nhds hb] with z hz
    exact (beta_i_shape_a a z x ha hz hx.le h1).deriv.symm
  exact (beta_i_shape_ab a b x ha hb hx.le h1).congr_of_eventuallyEq he

theorem shape_a_x_derivative (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun z => shapeA a b z) (ax a b x) x := by
  have he : (fun z => shapeA a b z) =ᶠ[𝓝 x] (fun z => deriv (fun t => betaI t b z) a) := by
    filter_upwards [Ioo_mem_nhds hx h1] with z hz
    exact (beta_i_shape_a a b z ha hb hz.1.le hz.2).deriv.symm
  exact (beta_i_shape_a_threshold a b x ha hb hx h1).congr_of_eventuallyEq he

theorem shape_a_joint_derivative (a b x : ℝ) (h : interior (a,b,x)) :
    HasFDerivAt (fun p : Point => shapeA p.1 p.2.1 p.2.2)
      (tripleLin (shapeAA a b x) (shapeAB a b x) (ax a b x)) (a,b,x) := by
  apply triple_derivative_of_partials shapeA shapeAA shapeAB ax a b x h
  · intro p hp; exact shape_a_a_derivative _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · intro p hp; exact shape_a_b_derivative _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · intro p hp; exact shape_a_x_derivative _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · exact aa_continuous
  · exact ab_continuous
  · exact ax_continuous

theorem shape_b_a_derivative (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun z => shapeB z b x) (shapeAB a b x) a := by
  have he : (fun z => shapeB z b x) =ᶠ[𝓝 a] (fun z => deriv (fun t => betaI z t x) b) := by
    filter_upwards [Ioi_mem_nhds ha] with z hz
    exact (beta_i_shape_b z b x hz hb hx.le h1).deriv.symm
  exact (beta_i_shape_ba a b x ha hb hx.le h1).congr_of_eventuallyEq he

theorem shape_b_b_derivative (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun z => shapeB a z x) (shapeBB a b x) b := by
  have he : (fun z => shapeB a z x) =ᶠ[𝓝 b] (fun z => deriv (fun t => betaI a t x) z) := by
    filter_upwards [Ioi_mem_nhds hb] with z hz
    exact (beta_i_shape_b a z x ha hz hx.le h1).deriv.symm
  exact (beta_i_shape_bb a b x ha hb hx.le h1).congr_of_eventuallyEq he

theorem shape_b_x_derivative (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun z => shapeB a b z) (bx a b x) x := by
  have he : (fun z => shapeB a b z) =ᶠ[𝓝 x] (fun z => deriv (fun t => betaI a t z) b) := by
    filter_upwards [Ioo_mem_nhds hx h1] with z hz
    exact (beta_i_shape_b a b z ha hb hz.1.le hz.2).deriv.symm
  exact (beta_i_shape_b_threshold a b x ha hb hx h1).congr_of_eventuallyEq he

theorem shape_b_joint_derivative (a b x : ℝ) (h : interior (a,b,x)) :
    HasFDerivAt (fun p : Point => shapeB p.1 p.2.1 p.2.2)
      (tripleLin (shapeAB a b x) (shapeBB a b x) (bx a b x)) (a,b,x) := by
  apply triple_derivative_of_partials shapeB shapeAB shapeBB bx a b x h
  · intro p hp; exact shape_b_a_derivative _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · intro p hp; exact shape_b_b_derivative _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · intro p hp; exact shape_b_x_derivative _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · exact ab_continuous
  · exact bb_continuous
  · exact bx_continuous

theorem beta_pdf_x_derivative (a b x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (betaPdf a b) (xx a b x) x := by
  convert (beta_density_derivative a b x hx h1).div_const (betaNorm a b) using 1
  · rfl
  · unfold xx betaPdf; ring

theorem beta_pdf_joint_derivative (a b x : ℝ) (h : interior (a,b,x)) :
    HasFDerivAt (fun p : Point => betaPdf p.1 p.2.1 p.2.2)
      (tripleLin (ax a b x) (bx a b x) (xx a b x)) (a,b,x) := by
  apply triple_derivative_of_partials betaPdf ax bx xx a b x h
  · intro p hp; exact beta_pdf_shape_a _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · intro p hp; exact beta_pdf_shape_b _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · intro p hp; exact beta_pdf_x_derivative _ _ _ hp.2.2.1 hp.2.2.2
  · exact ax_continuous
  · exact bx_continuous
  · exact xx_continuous

noncomputable def tripleGradient (f : Point → ℝ) (p : Point) : Point :=
  (fderiv ℝ f p (1,0,0), fderiv ℝ f p (0,1,0), fderiv ℝ f p (0,0,1))

noncomputable def tripleHessian (aa ab ax bb bx xx : ℝ) : Point →L[ℝ] Point :=
  (tripleLin aa ab ax).prod ((tripleLin ab bb bx).prod (tripleLin ax bx xx))

theorem triple_hessian_apply (aa ab ax bb bx xx : ℝ) (v : Point) :
    tripleHessian aa ab ax bb bx xx v = (aa*v.1+ab*v.2.1+ax*v.2.2,
      ab*v.1+bb*v.2.1+bx*v.2.2,ax*v.1+bx*v.2.1+xx*v.2.2) := by
  simp [tripleHessian,triple_lin_apply]

theorem beta_gradient_eq (a b x : ℝ) (h : interior (a,b,x)) :
    tripleGradient (fun p => betaI p.1 p.2.1 p.2.2) (a,b,x) = (shapeA a b x,shapeB a b x,betaPdf a b x) := by
  rw [tripleGradient,(beta_i_joint_derivative a b x h).fderiv]
  simp [triple_lin_apply]

theorem beta_gradient_joint_derivative (a b x : ℝ) (h : interior (a,b,x)) :
    HasFDerivAt (tripleGradient (fun p => betaI p.1 p.2.1 p.2.2))
      (tripleHessian (shapeAA a b x) (shapeAB a b x) (ax a b x) (shapeBB a b x) (bx a b x) (xx a b x)) (a,b,x) := by
  have hd := (shape_a_joint_derivative a b x h).prodMk ((shape_b_joint_derivative a b x h).prodMk (beta_pdf_joint_derivative a b x h))
  apply hd.congr_of_eventuallyEq
  filter_upwards [interior_near (a,b,x) h] with q hq
  exact beta_gradient_eq q.1 q.2.1 q.2.2 hq

end AxiomADResearch.BetaJointHessian
