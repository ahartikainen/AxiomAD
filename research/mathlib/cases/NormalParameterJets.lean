import JointJetComposition
import DistributionJointJets
import NormalTailJets
import ScalarJetPrimitives

namespace AxiomADResearch.NormalParameterJets
open JointJetReference JointJetComposition FiniteJetCertificates
open ScalarJetAlgebra ScalarJetPrimitives BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates
open NormalDistributionCertificates NormalQuantileExistence NormalTailJets
open BetaJointDerivative DistributionJointJets
open Filter
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def normalProbabilityExact (z : ℝ) : ScalarJetAlgebra.ScalarJet ℝ :=
  ⟨normalCcdf z,-normalPdf z,z*normalPdf z⟩

noncomputable def normalLogProbabilityExact (z : ℝ) : ScalarJetAlgebra.ScalarJet ℝ :=
  ⟨Real.log (normalCcdf z),-hazard z,z*hazard z-hazard z^2⟩

theorem normal_probability_scalar_jet (z : ℝ) : IsJet normalCcdf z (normalProbabilityExact z) := by
  have hd := (normal_pdf_derivative z).neg
  convert jet_of_field normalCcdf (fun z => -normalPdf z) z _
    (Eventually.of_forall ccdf_derivative) hd using 1
  simp [normalProbabilityExact]

theorem normal_log_probability_scalar_jet (z : ℝ) :
    IsJet (fun z => Real.log (normalCcdf z)) z (normalLogProbabilityExact z) :=
  ⟨rfl,log_ccdf_derivative z,log_ccdf_second z,
    Eventually.of_forall fun t => (log_ccdf_derivative t).differentiableAt⟩

def normalProbabilityBounds (z h : ℚ) (n p order : ℕ) : Option (ScalarJetAlgebra.ScalarJet Bounds) := do
  let v ← normalCcdfFull z h n p order
  let l ← logPdfFull z p order
  let f ← expInterval l order
  pure ⟨v,neg f,scale f z⟩

theorem normal_probability_bounds_sound (z h : ℚ) (n p order : ℕ) (b : ScalarJetAlgebra.ScalarJet Bounds)
    (hc : normalProbabilityBounds z h n p order = some b) : b.encloses (normalProbabilityExact z) := by
  unfold normalProbabilityBounds at hc
  obtain ⟨v,hv,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨l,hl,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨f,hf,hc⟩ := Option.bind_eq_some_iff.mp hc
  simp only [Option.pure_def,Option.some.injEq] at hc
  subst b
  have he := exp_interval_sound l f _ order (log_pdf_full_sound _ _ _ _ hl) hf
  rw [Real.exp_log (normal_pdf_pos z)] at he
  exact ⟨normal_ccdf_full_sound _ _ _ _ _ _ hv,neg_sound _ _ he,scale_sound _ _ _ he⟩

def normalLogProbabilityBounds (z h : ℚ) (n p order : ℕ) : Option (ScalarJetAlgebra.ScalarJet Bounds) := do
  let a ← normalLogTailJet z h n p order
  pure ⟨a.value,a.first,a.second⟩

theorem normal_log_probability_bounds_sound (z h : ℚ) (n p order : ℕ) (b : ScalarJetAlgebra.ScalarJet Bounds)
    (hc : normalLogProbabilityBounds z h n p order = some b) : b.encloses (normalLogProbabilityExact z) := by
  unfold normalLogProbabilityBounds at hc
  obtain ⟨v,hv,hc⟩ := Option.bind_eq_some_iff.mp hc
  simp only [Option.pure_def,Option.some.injEq] at hc
  subst b
  exact normal_log_tail_jet_sound _ _ _ _ _ _ hv

/-- The order of the coordinates is (observation, location, scale).
    Negative sign selects the CDF and positive sign the CCDF. -/
noncomputable def signedStandardize (s : ℝ) (q : Point) : ℝ := s*(q.1-q.2.1)/q.2.2

noncomputable def affineJet (L : Point →L[ℝ] ℝ) (p : Point) : Jet 3 ℝ :=
  ⟨L p,fun i => L (tripleBasis i),fun _ _ => 0⟩

noncomputable def standardizedExact (s : ℝ) (p : Point) : Jet 3 ℝ :=
  productExact (affineJet (tripleLin s (-s) 0) p)
    (composeExact (reciprocalExact p.2.2) (affineJet (tripleLin 0 0 1) p))

theorem affine_jet_sound (L : Point →L[ℝ] ℝ) (p : Point) : IsJointJet L tripleBasis p (affineJet L p) := by
  simpa [affineJet] using linear_joint L 0 tripleBasis p

theorem standardized_joint (s : ℝ) (p : Point) (hs : 0 < p.2.2) :
    IsJointJet (signedStandardize s) tripleBasis p (standardizedExact s p) := by
  have hn := affine_jet_sound (tripleLin s (-s) 0) p
  have hd := affine_jet_sound (tripleLin 0 0 1) p
  have he : tripleLin 0 0 1 p = p.2.2 := by simp [triple_lin_apply]
  have hi : IsJet (fun t => t⁻¹) (tripleLin 0 0 1 p) (reciprocalExact p.2.2) := by rw [he]; exact reciprocal_jet _ hs.ne'
  have h := product_joint hn (compose_joint hd hi)
  have hfun : (fun q : Point => tripleLin s (-s) 0 q*(tripleLin 0 0 1 q)⁻¹) = signedStandardize s := by
    funext q
    rw [signedStandardize,div_eq_mul_inv,triple_lin_apply,triple_lin_apply]
    ring
  rwa [hfun] at h

/-- Exact rational full derivative array; no approximation of the
    standardization or coordinate contractions is needed. -/
def standardizedRational (s x m sigma : ℚ) : Jet 3 ℚ :=
  let z := s*(x-m)/sigma
  ⟨z,![s/sigma,-s/sigma,-z/sigma],
    ![![0,0,-s/sigma^2],![0,0,s/sigma^2],![-s/sigma^2,s/sigma^2,2*z/sigma^2]]⟩

def pointJet (j : Jet 3 ℚ) : Jet 3 Bounds := ⟨point j.value,fun i => point (j.grad i),fun i k => point (j.hess i k)⟩

set_option linter.unusedTactic false in
theorem standardized_bounds_sound (s x m sigma : ℚ) (hs : 0 < sigma) :
    (pointJet (standardizedRational s x m sigma)).encloses
      (standardizedExact s ((x:ℝ),(m:ℝ),(sigma:ℝ))) := by
  have hn : (sigma:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨?_,?_,?_⟩
  · unfold pointJet standardizedRational standardizedExact productExact composeExact affineJet reciprocalExact
    simp only [triple_lin_apply,zero_mul,add_zero,Bounds.encloses,point]
    push_cast
    constructor <;> (apply le_of_eq; field_simp [hn]; ring)
  · intro i; fin_cases i <;> simp [pointJet,standardizedRational,standardizedExact,productExact,composeExact,affineJet,reciprocalExact,
      tripleBasis,triple_lin_apply,point,Bounds.encloses] <;> push_cast <;> constructor <;> (apply le_of_eq; field_simp [hn] <;> ring)
  · intro i k; fin_cases i <;> fin_cases k <;> simp [pointJet,standardizedRational,standardizedExact,productExact,composeExact,affineJet,reciprocalExact,
      tripleBasis,triple_lin_apply,point,Bounds.encloses] <;> push_cast <;> constructor <;> (apply le_of_eq; field_simp [hn] <;> ring)

/-- Both CDF and CCDF use a single certified full joint jet with active
    observation, location and scale; the logarithmic variant uses the direct
    hazard certificate rather than dividing rounded probabilities. -/
def normalScalarBounds (log : Bool) (z h : ℚ) (n p order : ℕ) : Option (ScalarJetAlgebra.ScalarJet Bounds) :=
  if log then normalLogProbabilityBounds z h n p order else normalProbabilityBounds z h n p order

def normalParameterBounds (cdf log : Bool) (x m sigma h : ℚ) (n p order : ℕ) : Option (Jet 3 Bounds) :=
  if 0 < sigma then do
    let s : ℚ := if cdf then -1 else 1
    let j := standardizedRational s x m sigma
    let out ← normalScalarBounds log j.value h n p order
    pure (composeBounds out (pointJet j))
  else none

noncomputable def normalParameter (cdf log : Bool) (q : Point) : ℝ :=
  let z := signedStandardize (if cdf then -1 else 1) q
  if log then Real.log (normalCcdf z) else normalCcdf z

theorem normal_parameter_bounds_sound (cdf log : Bool) (x m sigma h : ℚ) (n p order : ℕ)
    (out : Jet 3 Bounds) (hc : normalParameterBounds cdf log x m sigma h n p order = some out) :
    ∃ j, IsJointJet (normalParameter cdf log) tripleBasis ((x:ℝ),(m:ℝ),(sigma:ℝ)) j ∧ out.encloses j := by
  unfold normalParameterBounds at hc
  split at hc
  next hs =>
    obtain ⟨v,hv,hc⟩ := Option.bind_eq_some_iff.mp hc
    simp only [Option.pure_def,Option.some.injEq] at hc
    subst out
    let s : ℚ := if cdf then -1 else 1
    have hs' : 0 < (sigma:ℝ) := by exact_mod_cast hs
    have hj := standardized_joint (s:ℝ) ((x:ℝ),(m:ℝ),(sigma:ℝ)) hs'
    have hb := standardized_bounds_sound s x m sigma hs
    have hz : ((standardizedRational s x m sigma).value:ℝ) = signedStandardize (s:ℝ) ((x:ℝ),(m:ℝ),(sigma:ℝ)) := by
      simp [standardizedRational,signedStandardize]
    cases log
    · simp [normalScalarBounds] at hv
      have hvo := normal_probability_bounds_sound _ _ _ _ _ _ hv
      have hd := normal_probability_scalar_jet (↑(standardizedRational s x m sigma).value)
      rw [hz] at hd
      change v.encloses (normalProbabilityExact (↑(standardizedRational s x m sigma).value : ℝ)) at hvo
      rw [hz] at hvo
      have hh := compose_numerical_joint hj hd v _ hvo hb
      unfold normalParameter
      cases cdf <;> simpa [s] using hh
    · simp [normalScalarBounds] at hv
      have hvo := normal_log_probability_bounds_sound _ _ _ _ _ _ hv
      have hd := normal_log_probability_scalar_jet (↑(standardizedRational s x m sigma).value)
      rw [hz] at hd
      change v.encloses (normalLogProbabilityExact (↑(standardizedRational s x m sigma).value : ℝ)) at hvo
      rw [hz] at hvo
      have hh := compose_numerical_joint hj hd v _ hvo hb
      unfold normalParameter
      cases cdf <;> simpa [s] using hh
  next _ => contradiction

theorem normal_parameter_reject_scale (cdf log : Bool) (x m sigma h : ℚ) (n p order : ℕ) (hs : sigma ≤ 0) :
    normalParameterBounds cdf log x m sigma h n p order = none := by simp [normalParameterBounds,not_lt.mpr hs]

theorem normal_parameter_cdf_semantics (log : Bool) (q : Point) :
    normalParameter true log q = if log then Real.log (normalCdf ((q.1-q.2.1)/q.2.2)) else normalCdf ((q.1-q.2.1)/q.2.2) := by
  have he : (-1:ℝ)*(q.1-q.2.1)/q.2.2 = -((q.1-q.2.1)/q.2.2) := by ring
  change (if log then Real.log (normalCcdf ((-1)*(q.1-q.2.1)/q.2.2)) else normalCcdf ((-1)*(q.1-q.2.1)/q.2.2)) = _
  rw [he]
  rfl

end AxiomADResearch.NormalParameterJets
