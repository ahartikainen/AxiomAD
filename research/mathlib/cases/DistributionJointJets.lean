import JointJetReference
import GammaJointHessian
import BetaJointHessian

namespace AxiomADResearch.DistributionJointJets
open JointJetReference FiniteJetCertificates JointMomentContinuity GammaJointHessian
open BetaJointDerivative BetaJointHessian IncompleteGammaCertificates IncompleteBetaCertificates
open IncompleteGammaShape IncompleteBetaShape GammaDerivativeCertificates
open ShapeJetCertificates ComplementShapeJets BinaryRangeReduction
open Filter
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

noncomputable def pairBasis : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
noncomputable def tripleBasis : Fin 3 → Point := ![(1,0,0),(0,1,0),(0,0,1)]

theorem pair_basis_span (v : ℝ × ℝ) :
    ∑ i, (![v.1,v.2] : Fin 2 → ℝ) i • pairBasis i = v := by
  simp [Fin.sum_univ_two,pairBasis]

theorem triple_basis_span (v : Point) :
    ∑ i, (![v.1,v.2.1,v.2.2] : Fin 3 → ℝ) i • tripleBasis i = v := by
  simp [Fin.sum_univ_three,tripleBasis]

theorem gamma_p_joint_jet (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    IsJointJet (fun q : ℝ × ℝ => gammaP q.1 q.2) pairBasis (a,x) (gammaLower a x) := by
  have hd := gamma_p_joint_derivative a x ha hx
  have hh := gamma_gradient_joint_derivative a x ha hx
  let r := gammaPdf a x*(Real.log x-psi a)
  let s := gammaPdf a x*((a-1)/x-1)
  let H : Fin 2 → (ℝ × ℝ) →L[ℝ] ℝ := ![pairLin (gammaShapeHessian a x) r,pairLin r s]
  refine joint_of_maps _ _ _ _ _ H rfl ?_ hd ?_ ?_ ?_
  · exact (positive_pair_near a x ha hx).mono fun q hq => (gamma_p_joint_derivative _ _ hq.1 hq.2).differentiableAt
  · intro i; fin_cases i <;> simp [gammaLower,pairBasis,pair_lin_apply]
  · intro i
    fin_cases i
    · exact hh.fst
    · exact hh.snd
  · intro i k; fin_cases i <;> fin_cases k <;> simp [gammaLower,H,r,s,pairBasis,pair_lin_apply]

theorem gamma_q_joint_jet (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    IsJointJet (fun q : ℝ × ℝ => gammaQ q.1 q.2) pairBasis (a,x) (upper (gammaLower a x)) :=
  complement_joint (gamma_p_joint_jet a x ha hx)

theorem beta_i_joint_jet (a b x : ℝ) (h : interior (a,b,x)) :
    IsJointJet (fun q : Point => betaI q.1 q.2.1 q.2.2) tripleBasis (a,b,x) (betaLower a b x) := by
  have hd := beta_i_joint_derivative a b x h
  have hh := beta_gradient_joint_derivative a b x h
  let H : Fin 3 → Point →L[ℝ] ℝ :=
    ![tripleLin (shapeAA a b x) (shapeAB a b x) (ax a b x),
      tripleLin (shapeAB a b x) (shapeBB a b x) (bx a b x),
      tripleLin (ax a b x) (bx a b x) (xx a b x)]
  refine joint_of_maps _ _ _ _ _ H rfl ?_ hd ?_ ?_ ?_
  · exact (interior_near (a,b,x) h).mono fun q hq => (beta_i_joint_derivative _ _ _ hq).differentiableAt
  · intro i; fin_cases i <;> simp [betaLower,tripleBasis,triple_lin_apply]
  · intro i
    fin_cases i
    · exact hh.fst
    · exact hh.snd.fst
    · exact hh.snd.snd
  · intro i k; fin_cases i <;> fin_cases k <;> simp [betaLower,H,ax,bx,xx,tripleBasis,triple_lin_apply]

theorem beta_ccdf_joint_jet (a b x : ℝ) (h : interior (a,b,x)) :
    IsJointJet (fun q : Point => 1-betaI q.1 q.2.1 q.2.2) tripleBasis (a,b,x) (upper (betaLower a b x)) :=
  complement_joint (beta_i_joint_jet a b x h)

/-- These four entry points connect the accepted numerical computation to the
    real function, its actual gradient field and its Hessian. -/
theorem gamma_p_numerical_joint (a x : ℚ) (depth n order : ℕ) (v : GammaJet)
    (h : gammaJetFull a x depth n order = some v) :
    ∃ j, IsJointJet (fun q : ℝ × ℝ => gammaP q.1 q.2) pairBasis ((a:ℝ),(x:ℝ)) j ∧ (gammaBounds v).encloses j := by
  obtain ⟨ha,hx,_⟩ := gamma_jet_full_sound _ _ _ _ _ _ h
  exact ⟨gammaLower a x,gamma_p_joint_jet a x (by exact_mod_cast ha) (by exact_mod_cast hx),gamma_lower_encloses _ _ _ _ _ _ h⟩

theorem gamma_q_numerical_joint (a x cutoff : ℚ) (depth n order : ℕ) (v : GammaJet)
    (h : gammaUpperJet a x cutoff depth n order = some v) :
    ∃ j, IsJointJet (fun q : ℝ × ℝ => gammaQ q.1 q.2) pairBasis ((a:ℝ),(x:ℝ)) j ∧ (gammaBounds v).encloses j := by
  obtain ⟨ha,hx,_⟩ := gamma_upper_jet_sound _ _ _ _ _ _ _ h
  exact ⟨upper (gammaLower a x),gamma_q_joint_jet a x (by exact_mod_cast ha) (by exact_mod_cast hx),gamma_upper_encloses _ _ _ _ _ _ _ h⟩

theorem beta_i_numerical_joint (a b x : ℚ) (depth n order : ℕ) (v : BetaJet)
    (h : betaJetFull a b x depth n order = some v) :
    ∃ j, IsJointJet (fun q : Point => betaI q.1 q.2.1 q.2.2) tripleBasis ((a:ℝ),(b:ℝ),(x:ℝ)) j ∧ (betaBounds v).encloses j := by
  obtain ⟨ha,hb,hx,h1,_⟩ := beta_jet_full_sound _ _ _ _ _ _ _ h
  have hi : interior ((a:ℝ),(b:ℝ),(x:ℝ)) := by
    change 0 < (a:ℝ) ∧ 0 < (b:ℝ) ∧ 0 < (x:ℝ) ∧ (x:ℝ) < 1
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb,by exact_mod_cast hx,by exact_mod_cast h1⟩
  exact ⟨betaLower a b x,beta_i_joint_jet a b x hi,beta_lower_encloses _ _ _ _ _ _ _ h⟩

theorem beta_ccdf_numerical_joint (a b x : ℚ) (depth n order : ℕ) (v : BetaJet)
    (h : betaUpperJet a b x depth n order = some v) :
    ∃ j, IsJointJet (fun q : Point => 1-betaI q.1 q.2.1 q.2.2) tripleBasis ((a:ℝ),(b:ℝ),(x:ℝ)) j ∧ (betaBounds v).encloses j := by
  obtain ⟨ha,hb,hx,h1,_⟩ := beta_upper_jet_sound _ _ _ _ _ _ _ h
  have hi : interior ((a:ℝ),(b:ℝ),(x:ℝ)) := by
    change 0 < (a:ℝ) ∧ 0 < (b:ℝ) ∧ 0 < (x:ℝ) ∧ (x:ℝ) < 1
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb,by exact_mod_cast hx,by exact_mod_cast h1⟩
  exact ⟨upper (betaLower a b x),beta_ccdf_joint_jet a b x hi,beta_upper_encloses _ _ _ _ _ _ _ h⟩

end AxiomADResearch.DistributionJointJets
