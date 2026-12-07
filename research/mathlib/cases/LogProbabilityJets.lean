import ShapeJetCertificates
import IncompleteGammaTail

namespace AxiomADResearch.LogProbabilityJets
open ShapeJetCertificates IncompleteGammaShape IncompleteBetaShape IncompleteGammaCertificates
open IncompleteBetaCertificates IncompleteGammaTail BinaryRangeReduction StableRangeCertificates
open SignedIntervalCertificates Real Set Filter
open scoped Topology
set_option maxHeartbeats 3000000

/-- The log probability's second partial is computed from the probability
    jet. This is independent of the particular distribution or coordinate. -/
theorem log_partial {p : ℝ → ℝ} {x dp : ℝ} (h : HasDerivAt p dp x) (hp : 0 < p x) :
    HasDerivAt (fun t => Real.log (p t)) (dp/p x) x := h.log hp.ne'

theorem log_score_partial {p q : ℝ → ℝ} {x dp dq : ℝ}
    (hp : HasDerivAt p dp x) (hq : HasDerivAt q dq x) (hpos : 0 < p x) :
    HasDerivAt (fun t => q t/p t) (dq/p x-q x*dp/(p x)^2) x := by
  convert hq.div hp hpos.ne' using 1
  field_simp

/-- Reject an uncertain or nonpositive denominator before dividing or
    taking the logarithm. Reuse this guard for any Hessian coordinate. -/
def logFirst (p d : Bounds) : Option Bounds :=
  if 0 < p.lo then quotient d p else none

def logSecond (p di dj dij : Bounds) : Option Bounds :=
  if 0 < p.lo then do
    let a ← quotient dij p
    let b ← quotient (product di dj) (product p p)
    pure (subBounds a b)
  else none

theorem log_first_sound (p d v : Bounds) (x dx : ℝ) (hp : p.encloses x) (hd : d.encloses dx)
    (h : logFirst p d = some v) : 0 < x ∧ v.encloses (dx/x) := by
  unfold logFirst at h
  split at h
  next hx => exact ⟨(show (0:ℝ) < p.lo from by exact_mod_cast hx).trans_le hp.1,(quotient_sound _ _ _ _ _ hd hp h).2⟩
  next _ => contradiction

theorem log_second_sound (p di dj dij v : Bounds) (x xi xj xij : ℝ)
    (hp : p.encloses x) (hi : di.encloses xi) (hj : dj.encloses xj) (hij : dij.encloses xij)
    (h : logSecond p di dj dij = some v) :
    0 < x ∧ v.encloses (xij/x-xi*xj/x^2) := by
  unfold logSecond at h
  split at h
  next hx =>
    rcases Option.bind_eq_some_iff.mp h with ⟨a,ha,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨b,hb,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst v
    have he := (quotient_sound _ _ _ _ _ hij hp ha).2
    have hf := (quotient_sound _ _ _ _ _ (product_sound _ _ _ _ hi hj) (product_sound _ _ _ _ hp hp) hb).2
    exact ⟨(show (0:ℝ) < p.lo from by exact_mod_cast hx).trans_le hp.1,by simpa only [pow_two] using sub_bounds_sound _ _ _ _ he hf⟩
  next _ => contradiction

/-- Direct logarithmic gamma upper tail. In particular we do not take log
    of the difference between one and a rounded lower tail. -/
def gammaLogQFull (a x cutoff : ℚ) (depth n order : ℕ) : Option Bounds := do
  let p ← gammaQDirect a x cutoff depth n order
  logInterval p order

theorem gamma_log_q_full_sound (a x cutoff : ℚ) (depth n order : ℕ) (v : Bounds)
    (h : gammaLogQFull a x cutoff depth n order = some v) :
    0 < a ∧ 0 ≤ x ∧ v.encloses (Real.log (gammaQ a x)) := by
  unfold gammaLogQFull at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p,hp,h⟩
  obtain ⟨ha,hx,he⟩ := gamma_q_direct_sound _ _ _ _ _ _ _ hp
  exact ⟨ha,hx,log_interval_sound _ _ _ order he h⟩

def gammaLogPFull (a x : ℚ) (depth n order : ℕ) : Option Bounds := do
  let p ← gammaPFull a x depth n order
  logInterval p order

theorem gamma_log_p_full_sound (a x : ℚ) (depth n order : ℕ) (v : Bounds)
    (h : gammaLogPFull a x depth n order = some v) :
    0 < a ∧ 0 ≤ x ∧ v.encloses (Real.log (gammaP a x)) := by
  unfold gammaLogPFull at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p,hp,h⟩
  obtain ⟨ha,hx,he⟩ := gamma_p_full_sound _ _ _ _ _ _ hp
  exact ⟨ha,hx,log_interval_sound _ _ _ order he h⟩

def betaLogIFull (a b x : ℚ) (depth n order : ℕ) : Option Bounds := do
  let p ← betaIFull a b x depth n order
  logInterval p order

theorem beta_log_i_full_sound (a b x : ℚ) (depth n order : ℕ) (v : Bounds)
    (h : betaLogIFull a b x depth n order = some v) :
    0 < a ∧ 0 < b ∧ 0 ≤ x ∧ x ≤ 1 ∧ v.encloses (Real.log (betaI a b x)) := by
  unfold betaLogIFull at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p,hp,h⟩
  obtain ⟨ha,hb,hx,h1,he⟩ := beta_i_full_sound _ _ _ _ _ _ _ hp
  exact ⟨ha,hb,hx,h1,log_interval_sound _ _ _ order he h⟩

def betaLogCcdfFull (a b x : ℚ) (depth n order : ℕ) : Option Bounds := do
  let p ← betaCcdfFull a b x depth n order
  logInterval p order

theorem beta_log_ccdf_full_sound (a b x : ℚ) (depth n order : ℕ) (v : Bounds)
    (h : betaLogCcdfFull a b x depth n order = some v) :
    0 < a ∧ 0 < b ∧ 0 ≤ x ∧ x ≤ 1 ∧ v.encloses (Real.log (1-betaI a b x)) := by
  unfold betaLogCcdfFull at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p,hp,h⟩
  obtain ⟨ha,hb,hx,h1,he⟩ := beta_ccdf_full_sound _ _ _ _ _ _ _ hp
  exact ⟨ha,hb,hx,h1,log_interval_sound _ _ _ order he h⟩

end AxiomADResearch.LogProbabilityJets
