import JointJetReference
import DistributionJointJets
import BranchDerivatives
import ScalarJetAlgebra

namespace AxiomADResearch.Atan2JointJets
open JointJetReference FiniteJetCertificates DistributionJointJets JointMomentContinuity
open BranchDerivatives BranchDomainCertificates BinaryRangeReduction ScalarJetAlgebra
open Filter
open scoped Topology
set_option maxHeartbeats 900000

abbrev Point := ℝ × ℝ

def smooth (p : Point) : Prop := 0 < p.1 ∨ p.2 ≠ 0

noncomputable def den (p : Point) : ℝ := p.1^2+p.2^2
noncomputable def angle (p : Point) : ℝ := atan2Real p.2 p.1
noncomputable def gx (p : Point) : ℝ := -p.2/den p
noncomputable def gy (p : Point) : ℝ := p.1/den p
noncomputable def hxx (p : Point) : ℝ := 2*p.1*p.2/(den p)^2
noncomputable def hxy (p : Point) : ℝ := (p.2^2-p.1^2)/(den p)^2
noncomputable def hyy (p : Point) : ℝ := -2*p.1*p.2/(den p)^2

theorem smooth_near (p : Point) (h : smooth p) : ∀ᶠ q in 𝓝 p, smooth q := by
  rcases h with hp|hp
  · exact (continuousAt_const.eventually_lt continuousAt_fst hp).mono fun _ hq => Or.inl hq
  · exact (continuousAt_snd.eventually (isOpen_ne.mem_nhds hp)).mono fun _ hq => Or.inr hq

theorem den_pos (p : Point) (h : smooth p) : 0 < den p := by
  unfold den
  rcases h with hp|hp <;> positivity

theorem gx_joint_derivative (p : Point) (h : smooth p) :
    HasFDerivAt gx (pairLin (hxx p) (hxy p)) p := by
  have hf : HasFDerivAt (fun q : Point => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hg : HasFDerivAt (fun q : Point => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hd := (hf.pow 2).add (hg.pow 2)
  have hn := den_pos p h
  have hi := (hasDerivAt_inv hn.ne').comp_hasFDerivAt p hd
  have hh := hg.neg.mul hi
  convert hh using 1
  · funext q; simp [gx,den,div_eq_mul_inv]
  · apply ContinuousLinearMap.ext; intro q
    simp [pair_lin_apply,hxx,hxy,den,Function.comp_apply,smul_eq_mul]
    field_simp [hn.ne']
    ring

theorem gy_joint_derivative (p : Point) (h : smooth p) :
    HasFDerivAt gy (pairLin (hxy p) (hyy p)) p := by
  have hf : HasFDerivAt (fun q : Point => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hg : HasFDerivAt (fun q : Point => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hd := (hf.pow 2).add (hg.pow 2)
  have hn := den_pos p h
  have hi := (hasDerivAt_inv hn.ne').comp_hasFDerivAt p hd
  have hh := hf.mul hi
  convert hh using 1
  · funext q; simp [gy,den,div_eq_mul_inv]
  · apply ContinuousLinearMap.ext; intro q
    simp [pair_lin_apply,hxy,hyy,den,Function.comp_apply,smul_eq_mul]
    field_simp [hn.ne']
    ring

noncomputable def angleExact (p : Point) : Jet 2 ℝ :=
  ⟨angle p,![gx p,gy p],![![hxx p,hxy p],![hxy p,hyy p]]⟩

theorem angle_joint_jet (p : Point) (h : smooth p) : IsJointJet angle pairBasis p (angleExact p) := by
  have hd : HasFDerivAt angle (atanGradient p) p := atan2_fderiv p h
  have he (i : Fin 2) : coordinateGradient angle pairBasis i =ᶠ[𝓝 p] fun q => (![gx q,gy q] : Fin 2 → ℝ) i := by
    filter_upwards [smooth_near p h] with q hq
    have hh : HasFDerivAt angle (atanGradient q) q := atan2_fderiv q hq
    fin_cases i <;> simp [coordinateGradient,hh.fderiv,atanGradient,pairBasis,gx,gy,den,smul_eq_mul]
  let H : Fin 2 → Point →L[ℝ] ℝ := ![pairLin (hxx p) (hxy p),pairLin (hxy p) (hyy p)]
  refine joint_of_maps _ _ _ _ _ H rfl ?_ hd ?_ ?_ ?_
  · exact (smooth_near p h).mono fun q hq => (atan2_fderiv q hq).differentiableAt
  · intro i; fin_cases i <;> simp [angleExact,atanGradient,pairBasis,gx,gy,den,smul_eq_mul]
  · intro i
    fin_cases i
    · exact (gx_joint_derivative p h).congr_of_eventuallyEq (he 0)
    · exact (gy_joint_derivative p h).congr_of_eventuallyEq (he 1)
  · intro i k; fin_cases i <;> fin_cases k <;> simp [angleExact,H,pairBasis,pair_lin_apply]

/-- The value uses the certified principal-angle reduction. Derivative
    coordinates are exact rationals; the discontinuous negative real axis
    is rejected even though its value alone is defined. -/
def angleBounds (x y : ℚ) (n p : ℕ) : Option (Jet 2 Bounds) :=
  if 0 < x ∨ y ≠ 0 then do
    let a ← atan2Full y x n p
    let r := x^2+y^2
    pure ⟨a,![point (-y/r),point (x/r)],
      ![![point (2*x*y/r^2),point ((y^2-x^2)/r^2)],
        ![point ((y^2-x^2)/r^2),point (-2*x*y/r^2)]]⟩
  else none

theorem angle_bounds_sound (x y : ℚ) (n p : ℕ) (b : Jet 2 Bounds)
    (hc : angleBounds x y n p = some b) :
    IsJointJet angle pairBasis ((x:ℝ),(y:ℝ)) (angleExact (x,y)) ∧ b.encloses (angleExact (x,y)) := by
  unfold angleBounds at hc
  split at hc
  next hs =>
    obtain ⟨a,ha,hc⟩ := Option.bind_eq_some_iff.mp hc
    simp only [Option.pure_def,Option.some.injEq] at hc
    subst b
    have hs' : smooth ((x:ℝ),(y:ℝ)) := by
      change 0 < (x:ℝ) ∨ (y:ℝ) ≠ 0
      exact_mod_cast hs
    refine ⟨angle_joint_jet _ hs', (atan2_full_sound _ _ _ _ _ ha).2,?_,?_⟩
    · intro i; fin_cases i <;> simp [angleExact,gx,gy,den,point,Bounds.encloses]
    · intro i k; fin_cases i <;> fin_cases k <;> simp [angleExact,hxx,hxy,hyy,den,point,Bounds.encloses]
  next _ => contradiction

theorem angle_reject_branch (x : ℚ) (n p : ℕ) (hx : x ≤ 0) : angleBounds x 0 n p = none := by
  simp [angleBounds,not_lt.mpr hx]

end AxiomADResearch.Atan2JointJets
