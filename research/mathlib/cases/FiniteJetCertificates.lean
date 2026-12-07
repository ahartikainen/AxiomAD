import ComplementShapeJets
import Mathlib.Data.Fin.VecNotation

namespace AxiomADResearch.FiniteJetCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open ShapeJetCertificates LogProbabilityJets ComplementShapeJets
open IncompleteGammaCertificates IncompleteBetaCertificates IncompleteGammaShape IncompleteBetaShape
open GammaDerivativeCertificates
open scoped BigOperators
set_option maxHeartbeats 600000

/-- Coordinate-indexed jets keep the full Hessian (including mixed terms).
This is a numerical reference structure, not a proof of joint differentiability. -/
structure Jet (n : ℕ) (α : Type) where
  value : α
  grad : Fin n → α
  hess : Fin n → Fin n → α

def Jet.encloses {n : ℕ} (a : Jet n Bounds) (b : Jet n ℝ) : Prop :=
  a.value.encloses b.value ∧ (∀ i, (a.grad i).encloses (b.grad i)) ∧
    ∀ i j, (a.hess i j).encloses (b.hess i j)

def gammaBounds (g : GammaJet) : Jet 2 Bounds :=
  ⟨g.value, ![g.da,g.dx], ![![g.daa,g.dax],![g.dax,g.dxx]]⟩

def betaBounds (g : BetaJet) : Jet 3 Bounds :=
  ⟨g.value, ![g.da,g.db,g.dx], ![![g.daa,g.dab,g.dax],![g.dab,g.dbb,g.dbx],![g.dax,g.dbx,g.dxx]]⟩

noncomputable def gammaLower (a x : ℝ) : Jet 2 ℝ :=
  let da := gammaShapeScore a x
  let dx := gammaPdf a x
  let daa := gammaShapeHessian a x
  let dax := dx*(Real.log x-psi a)
  let dxx := dx*((a-1)/x-1)
  ⟨gammaP a x, ![da,dx], ![![daa,dax],![dax,dxx]]⟩

noncomputable def betaLower (a b x : ℝ) : Jet 3 ℝ :=
  let dx := betaPdf a b x
  let dax := dx*(Real.log x-scoreA a b)
  let dbx := dx*(Real.log (1-x)-scoreB a b)
  let dxx := dx*((a-1)/x-(b-1)/(1-x))
  ⟨betaI a b x, ![shapeA a b x,shapeB a b x,dx],
    ![![shapeAA a b x,shapeAB a b x,dax],![shapeAB a b x,shapeBB a b x,dbx],![dax,dbx,dxx]]⟩

noncomputable def upper {n : ℕ} (j : Jet n ℝ) : Jet n ℝ :=
  ⟨1-j.value, fun i => -j.grad i, fun i k => -j.hess i k⟩

theorem gamma_lower_encloses (a x : ℚ) (depth n order : ℕ) (v : GammaJet)
    (h : gammaJetFull a x depth n order = some v) : (gammaBounds v).encloses (gammaLower a x) := by
  obtain ⟨_,_,hv,ha,hx,haa,hax,hxx⟩ := gamma_jet_full_sound _ _ _ _ _ _ h
  refine ⟨hv,?_,?_⟩
  · intro i; fin_cases i <;> first | exact ha | exact hx
  · intro i j; fin_cases i <;> fin_cases j <;> first | exact haa | exact hax | exact hxx

theorem gamma_upper_encloses (a x cutoff : ℚ) (depth n order : ℕ) (v : GammaJet)
    (h : gammaUpperJet a x cutoff depth n order = some v) : (gammaBounds v).encloses (upper (gammaLower a x)) := by
  obtain ⟨_,_,hv,ha,hx,haa,hax,hxx⟩ := gamma_upper_jet_sound _ _ _ _ _ _ _ h
  refine ⟨hv,?_,?_⟩
  · intro i; fin_cases i <;> first | exact ha | exact hx
  · intro i j; fin_cases i <;> fin_cases j <;> first | exact haa | exact hax | exact hxx

theorem beta_lower_encloses (a b x : ℚ) (depth n order : ℕ) (v : BetaJet)
    (h : betaJetFull a b x depth n order = some v) : (betaBounds v).encloses (betaLower a b x) := by
  obtain ⟨_,_,_,_,hv,ha,hb,hx,haa,hab,hbb,hax,hbx,hxx⟩ := beta_jet_full_sound _ _ _ _ _ _ _ h
  refine ⟨hv,?_,?_⟩
  · intro i; fin_cases i <;> first | exact ha | exact hb | exact hx
  · intro i j; fin_cases i <;> fin_cases j <;> first | exact haa | exact hab | exact hbb | exact hax | exact hbx | exact hxx

theorem beta_upper_encloses (a b x : ℚ) (depth n order : ℕ) (v : BetaJet)
    (h : betaUpperJet a b x depth n order = some v) : (betaBounds v).encloses (upper (betaLower a b x)) := by
  obtain ⟨_,_,_,_,hv,ha,hb,hx,haa,hab,hbb,hax,hbx,hxx⟩ := beta_upper_jet_sound _ _ _ _ _ _ _ h
  refine ⟨hv,?_,?_⟩
  · intro i; fin_cases i <;> first | exact ha | exact hb | exact hx
  · intro i j; fin_cases i <;> fin_cases j <;> first | exact haa | exact hab | exact hbb | exact hax | exact hbx | exact hxx

/-- Evaluate any log-jet coordinate pair atomically, rejecting if any needed
certificate is inconclusive. The same guard covers all diagonal and mixed entries. -/
structure LogCoordinate where
  value : Bounds
  di : Bounds
  dj : Bounds
  dij : Bounds

def logCoordinate {n : ℕ} (j : Jet n Bounds) (i k : Fin n) (order : ℕ) : Option LogCoordinate := do
  let v ← logInterval j.value order
  let di ← logFirst j.value (j.grad i)
  let dj ← logFirst j.value (j.grad k)
  let dij ← logSecond j.value (j.grad i) (j.grad k) (j.hess i k)
  pure ⟨v,di,dj,dij⟩

theorem log_coordinate_sound {n : ℕ} (b : Jet n Bounds) (j : Jet n ℝ) (i k : Fin n)
    (order : ℕ) (out : LogCoordinate) (hb : b.encloses j) (h : logCoordinate b i k order = some out) :
    0 < j.value ∧ out.value.encloses (Real.log j.value) ∧
    out.di.encloses (j.grad i/j.value) ∧ out.dj.encloses (j.grad k/j.value) ∧
    out.dij.encloses (j.hess i k/j.value-j.grad i*j.grad k/j.value^2) := by
  unfold logCoordinate at h
  rcases Option.bind_eq_some_iff.mp h with ⟨v,hv,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨di,hi,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨dj,hj,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨dij,hij,h⟩
  simp only [Option.pure_def,Option.some.injEq] at h
  subst out
  obtain ⟨hp,he⟩ := log_first_sound _ _ _ _ _ hb.1 (hb.2.1 i) hi
  exact ⟨hp,log_interval_sound _ _ _ _ hb.1 hv,he,
    (log_first_sound _ _ _ _ _ hb.1 (hb.2.1 k) hj).2,
    (log_second_sound _ _ _ _ _ _ _ _ _ hb.1 (hb.2.1 i) (hb.2.1 k) (hb.2.2 i k) hij).2⟩

/-- Exact rational accumulation for a row of a numerical Hessian.
No independence assumption on the intervals is needed. -/
def sumBounds {n : ℕ} (b : Fin n → Bounds) : Bounds :=
  ⟨∑ i, (b i).lo,∑ i, (b i).hi⟩

theorem sum_bounds_sound {n : ℕ} (b : Fin n → Bounds) (x : Fin n → ℝ)
    (h : ∀ i, (b i).encloses (x i)) : (sumBounds b).encloses (∑ i, x i) := by
  unfold sumBounds Bounds.encloses
  push_cast
  exact ⟨Finset.sum_le_sum (fun i _ => (h i).1),Finset.sum_le_sum (fun i _ => (h i).2)⟩

def hvpBounds {n : ℕ} (b : Jet n Bounds) (v : Fin n → ℚ) (i : Fin n) : Bounds :=
  sumBounds fun k => scale (b.hess i k) (v k)

theorem hvp_bounds_sound {n : ℕ} (b : Jet n Bounds) (j : Jet n ℝ) (v : Fin n → ℚ) (i : Fin n)
    (hb : b.encloses j) : (hvpBounds b v i).encloses (∑ k, (v k:ℝ)*j.hess i k) := by
  exact sum_bounds_sound _ _ fun k => scale_sound _ _ _ (hb.2.2 i k)

/-- Compose a certified jet with an exact direction and acceleration.
The second-order curve rule also accounts for changing input tangents. -/
def curveFirst {n : ℕ} (b : Jet n Bounds) (v : Fin n → ℚ) : Bounds :=
  sumBounds fun i => scale (b.grad i) (v i)

def curveSecond {n : ℕ} (b : Jet n Bounds) (v a : Fin n → ℚ) : Bounds :=
  add (sumBounds fun i => scale (hvpBounds b v i) (v i)) (curveFirst b a)

theorem curve_first_sound {n : ℕ} (b : Jet n Bounds) (j : Jet n ℝ) (v : Fin n → ℚ)
    (hb : b.encloses j) : (curveFirst b v).encloses (∑ i, (v i:ℝ)*j.grad i) :=
  sum_bounds_sound _ _ fun i => scale_sound _ _ _ (hb.2.1 i)

theorem curve_second_sound {n : ℕ} (b : Jet n Bounds) (j : Jet n ℝ) (v a : Fin n → ℚ)
    (hb : b.encloses j) : (curveSecond b v a).encloses
      ((∑ i, (v i:ℝ)*(∑ k, (v k:ℝ)*j.hess i k))+(∑ i, (a i:ℝ)*j.grad i)) :=
  add_sound _ _ _ _ (sum_bounds_sound _ _ fun i => scale_sound _ _ _ (hvp_bounds_sound b j v i hb))
    (curve_first_sound b j a hb)

end AxiomADResearch.FiniteJetCertificates
