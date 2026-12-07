import UpperGammaMoments
import LogProbabilityJets

namespace AxiomADResearch.ComplementShapeJets
open UpperGammaMoments ShapeJetCertificates LogProbabilityJets IncompleteGammaShape
open IncompleteGammaCertificates IncompleteGammaTail IncompleteBetaShape IncompleteBetaCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open GammaDerivativeCertificates LogGammaCertificate Real Set Filter
open scoped Topology
set_option maxHeartbeats 4000000

/-- Upper gamma value, first and second partials: direct log moments for
shape derivatives and the local pdf for threshold derivatives. -/
def gammaUpperJet (a x cutoff : ℚ) (depth n order : ℕ) : Option GammaJet :=
  if 0 < x then do
    let m0 ← upperMomentFull a x cutoff 0 depth n order
    let m1 ← upperMomentFull a x cutoff 1 depth n order
    let m2 ← upperMomentFull a x cutoff 2 depth n order
    let s ← psiFull a n order
    let ds ← trigammaFull a n
    let d ← gammaDensityFull a x order
    let g ← gammaFull a n order
    let f ← quotient d g
    let l ← logAuto x order
    pure ⟨m0,firstShape m0 m1 s,neg f,secondShape m0 m1 m2 s ds,
      neg (product f (subBounds l s)),scale f (1-(a-1)/x)⟩
  else none

theorem gamma_upper_jet_sound (a x cutoff : ℚ) (depth n order : ℕ) (v : GammaJet)
    (h : gammaUpperJet a x cutoff depth n order = some v) :
    0 < a ∧ 0 < x ∧ v.value.encloses (gammaQ a x) ∧
    v.da.encloses (-gammaShapeScore a x) ∧ v.dx.encloses (-gammaPdf a x) ∧
    v.daa.encloses (-gammaShapeHessian a x) ∧
    v.dax.encloses (-(gammaPdf a x*(Real.log x-psi a))) ∧
    v.dxx.encloses (-(gammaPdf a x*(((a:ℝ)-1)/(x:ℝ)-1))) := by
  unfold gammaUpperJet at h
  split at h
  next hx =>
    rcases Option.bind_eq_some_iff.mp h with ⟨m0,h0,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨m1,h1,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨m2,h2,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨s,hs,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨ds,hds,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨d,hd,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨g,hg,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨f,hf,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨l,hl,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst v
    obtain ⟨ha,_,_,hm0⟩ := upper_moment_full_sound _ _ _ _ _ _ _ _ h0
    have har : 0 < (a:ℝ) := by exact_mod_cast ha
    have hxr : 0 ≤ (x:ℝ) := by exact_mod_cast hx.le
    have hm1 := (upper_moment_full_sound _ _ _ _ _ _ _ _ h1).2.2.2
    have hm2 := (upper_moment_full_sound _ _ _ _ _ _ _ _ h2).2.2.2
    have hscore := (psi_full_sound _ _ _ _ hs).2
    have hcurv := (trigamma_full_sound _ _ _ hds).2
    have hpdf : f.encloses (gammaPdf a x) :=
      (quotient_sound _ _ _ _ _ (gamma_density_full_sound _ _ _ _ hd) (gamma_full_sound _ _ _ _ hg).2 hf).2
    have hda := first_shape_sound _ _ _ _ _ _ hm0 hm1 hscore
    have hdaa := second_shape_sound _ _ _ _ _ _ _ _ _ _ hm0 hm1 hm2 hscore hcurv
    rw [upper_shape_score _ _ har hxr] at hda
    rw [upper_shape_hessian _ _ har hxr] at hdaa
    rw [upper_moment_zero _ _ har hxr] at hm0
    have hlast := scale_sound f (1-(a-1)/x) _ hpdf
    push_cast at hlast
    refine ⟨ha,hx,hm0,hda,neg_sound _ _ hpdf,hdaa,
      neg_sound _ _ (product_sound _ _ _ _ hpdf (sub_bounds_sound _ _ _ _ (log_auto_sound _ _ _ hl).2 hscore)),?_⟩
    convert hlast using 1
    ring
  next _ => contradiction

/-- Differentiate the reflection identity in the two shape coordinates. -/
theorem reflect_shape_a (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    shapeB b a (1-x) = -shapeA a b x := by
  have h := beta_i_shape_b b a (1-x) hb ha (by linarith) (by linarith)
  have he : (fun t => 1-betaI t b x) =ᶠ[𝓝 a] fun t => betaI b t (1-x) := by
    filter_upwards [Ioi_mem_nhds ha] with t ht
    have hr := beta_reflection t b x ht hb hx.le h1.le
    linarith
  exact (h.congr_of_eventuallyEq he).unique ((beta_i_shape_a a b x ha hb hx.le h1).const_sub 1)

theorem reflect_shape_b (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    shapeA b a (1-x) = -shapeB a b x := by
  have h := reflect_shape_a b a (1-x) hb ha (by linarith) (by linarith)
  rw [sub_sub_cancel] at h
  linarith

theorem reflect_shape_aa (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    shapeBB b a (1-x) = -shapeAA a b x := by
  have h := beta_i_shape_bb b a (1-x) hb ha (by linarith) (by linarith)
  have he : (fun s => -deriv (fun t => betaI t b x) s) =ᶠ[𝓝 a]
      deriv (fun s => betaI b s (1-x)) := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    rw [(beta_i_shape_a s b x hs hb hx.le h1).deriv,
      (beta_i_shape_b b s (1-x) hb hs (by linarith) (by linarith)).deriv,
      reflect_shape_a s b x hs hb hx h1]
  exact (h.congr_of_eventuallyEq he).unique (beta_i_shape_aa a b x ha hb hx.le h1).neg

theorem reflect_shape_bb (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    shapeAA b a (1-x) = -shapeBB a b x := by
  have h := reflect_shape_aa b a (1-x) hb ha (by linarith) (by linarith)
  rw [sub_sub_cancel] at h
  linarith

theorem reflect_shape_ab (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : x < 1) :
    shapeAB b a (1-x) = -shapeAB a b x := by
  have h := beta_i_shape_ba b a (1-x) hb ha (by linarith) (by linarith)
  have he : (fun s => -deriv (fun t => betaI t s x) a) =ᶠ[𝓝 b]
      (fun s => deriv (fun t => betaI s t (1-x)) a) := by
    filter_upwards [Ioi_mem_nhds hb] with s hs
    rw [(beta_i_shape_a a s x ha hs hx.le h1).deriv,
      (beta_i_shape_b s a (1-x) hs ha (by linarith) (by linarith)).deriv,
      reflect_shape_a a s x ha hs hx h1]
  exact (h.congr_of_eventuallyEq he).unique (beta_i_shape_ab a b x ha hb hx.le h1).neg

theorem reflect_pdf (a b x : ℝ) : betaPdf b a (1-x) = betaPdf a b x := by
  unfold betaPdf
  rw [beta_density_reflect]
  unfold betaNorm
  rw [mul_comm (Real.Gamma b) (Real.Gamma a),add_comm b a]

/-- Swap shape coordinates and negate the threshold derivative. The Hessian
transforms by the two coordinate signs, not by negating every reflected entry. -/
def betaUpperJet (a b x : ℚ) (depth n order : ℕ) : Option BetaJet := do
  let j ← betaJetFull b a (1-x) depth n order
  pure ⟨j.value,j.db,j.da,neg j.dx,j.dbb,j.dab,j.daa,neg j.dbx,neg j.dax,j.dxx⟩

theorem beta_upper_jet_sound (a b x : ℚ) (depth n order : ℕ) (v : BetaJet)
    (h : betaUpperJet a b x depth n order = some v) :
    0 < a ∧ 0 < b ∧ 0 < x ∧ x < 1 ∧ v.value.encloses (1-betaI a b x) ∧
    v.da.encloses (-shapeA a b x) ∧ v.db.encloses (-shapeB a b x) ∧ v.dx.encloses (-betaPdf a b x) ∧
    v.daa.encloses (-shapeAA a b x) ∧ v.dab.encloses (-shapeAB a b x) ∧ v.dbb.encloses (-shapeBB a b x) ∧
    v.dax.encloses (-(betaPdf a b x*(Real.log x-scoreA a b))) ∧
    v.dbx.encloses (-(betaPdf a b x*(Real.log (1-x)-scoreB a b))) ∧
    v.dxx.encloses (-(betaPdf a b x*(((a:ℝ)-1)/x-((b:ℝ)-1)/(1-x)))) := by
  unfold betaUpperJet at h
  rcases Option.bind_eq_some_iff.mp h with ⟨j,hj,h⟩
  simp only [Option.pure_def,Option.some.injEq] at h
  subst v
  obtain ⟨hb,ha,hx,h1,hv,hb1,ha1,hpdf,hbb,hab,haa,hbx,hax,hxx⟩ := beta_jet_full_sound _ _ _ _ _ _ _ hj
  have hx' : 0 < x := by linarith
  have h1' : x < 1 := by linarith
  have har : 0 < (a:ℝ) := by exact_mod_cast ha
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have hxr : 0 < (x:ℝ) := by exact_mod_cast hx'
  have h1r : (x:ℝ) < 1 := by exact_mod_cast h1'
  push_cast at hv hb1 ha1 hpdf hbb hab haa hbx hax hxx
  have hval : betaI (b:ℝ) a (1-x) = 1-betaI a b x := by
    linarith only [beta_reflection (a:ℝ) b x har hbr hxr.le h1r.le]
  rw [hval] at hv
  rw [reflect_shape_b _ _ _ har hbr hxr h1r] at hb1
  rw [reflect_shape_a _ _ _ har hbr hxr h1r] at ha1
  rw [reflect_pdf] at hpdf hbx hax hxx
  rw [reflect_shape_bb _ _ _ har hbr hxr h1r] at hbb
  rw [reflect_shape_ab _ _ _ har hbr hxr h1r] at hab
  rw [reflect_shape_aa _ _ _ har hbr hxr h1r] at haa
  rw [sub_sub_cancel] at hax hxx
  have hsa : scoreB (b:ℝ) a = scoreA a b := by unfold scoreA scoreB; rw [add_comm (b:ℝ) (a:ℝ)]
  have hsb : scoreA (b:ℝ) a = scoreB a b := by unfold scoreA scoreB; rw [add_comm (b:ℝ) (a:ℝ)]
  rw [hsb] at hbx
  rw [hsa] at hax
  refine ⟨ha,hb,hx',h1',hv,ha1,hb1,neg_sound _ _ hpdf,haa,hab,hbb,
    neg_sound _ _ hax,neg_sound _ _ hbx,?_⟩
  convert hxx using 1
  ring

end AxiomADResearch.ComplementShapeJets
