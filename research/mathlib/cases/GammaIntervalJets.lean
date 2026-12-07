import GammaFamilyJets
import ConvergentExponential
import Mathlib.Analysis.Calculus.MeanValue

namespace AxiomADResearch.GammaIntervalJets
open HigherPolygamma GammaFamilyJets GammaDerivativeCertificates LogGammaCertificate
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates ScalarJetAlgebra ScalarJetPrimitives ConvergentExponential
open Real Set
set_option maxHeartbeats 1500000

/-- The positive reciprocal power sum decreases with its argument. -/
theorem power_series_antitone (p : ℕ) (hp : 2 ≤ p) : AntitoneOn (powerSeries p) (Ioi 0) := by
  intro x hx y hy hxy
  apply (power_series_summable p y hp hy).tsum_le_tsum _ (power_series_summable p x hp hx)
  intro i
  have hx' : 0 < x := hx
  gcongr

def powerSeriesInterval (p : ℕ) (a : Bounds) (n : ℕ) : Option Bounds := do
  let l ← powerSeriesFull p a.hi n
  let h ← powerSeriesFull p a.lo n
  pure ⟨l.lo,h.hi⟩

theorem power_series_interval_sound (p : ℕ) (a : Bounds) (x : ℝ) (ha : a.encloses x)
    (n : ℕ) (b : Bounds) (h : powerSeriesInterval p a n = some b) :
    2 ≤ p ∧ 0 < x ∧ b.encloses (powerSeries p x) := by
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨hp,hhi,hle⟩ := power_series_full_sound _ _ _ _ hl
  obtain ⟨_,hlo,hue⟩ := power_series_full_sound _ _ _ _ hu
  have hpos : 0 < (a.lo:ℝ) := by exact_mod_cast hlo
  have hx := hpos.trans_le ha.1
  have hy : 0 < (a.hi:ℝ) := by exact_mod_cast hhi
  exact ⟨hp,hx,hle.1.trans (power_series_antitone p hp hx hy ha.2),
    (power_series_antitone p hp hpos hx ha.1).trans hue.2⟩

def polyInterval (k : ℕ) (a : Bounds) (n : ℕ) : Option Bounds :=
  if 1 ≤ k then (powerSeriesInterval (k+1) a n).map (fun b => scale b ((-1:ℚ)^(k+1)*(k.factorial:ℚ))) else none

theorem poly_interval_sound (k : ℕ) (a : Bounds) (x : ℝ) (ha : a.encloses x)
    (n : ℕ) (b : Bounds) (h : polyInterval k a n = some b) :
    1 ≤ k ∧ 0 < x ∧ b.encloses (polyActual k x) := by
  unfold polyInterval at h
  split at h
  next hk =>
    cases he : powerSeriesInterval (k+1) a n <;> simp [he] at h
    next v =>
      subst b
      obtain ⟨_,hx,hv⟩ := power_series_interval_sound _ _ _ ha _ _ he
      rw [poly_actual_positive k hk x hx]
      exact ⟨hk,hx,by simpa [poly] using scale_sound v ((-1:ℚ)^(k+1)*(k.factorial:ℚ)) _ hv⟩
  next _ => contradiction

def polyIntervalJet (k : ℕ) (a : Bounds) (n : ℕ) : Option (ScalarJet Bounds) := do
  let v ← polyInterval k a n
  let d ← polyInterval (k+1) a n
  let h ← polyInterval (k+2) a n
  pure ⟨v,d,h⟩

theorem poly_interval_jet_sound (k : ℕ) (a : Bounds) (x : ℝ) (ha : a.encloses x)
    (n : ℕ) (b : ScalarJet Bounds) (h : polyIntervalJet k a n = some b) :
    ∃ j, IsJet (polyActual k) x j ∧ b.encloses j := by
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨hk,hx,hv⟩ := poly_interval_sound _ _ _ ha _ _ hv
  obtain ⟨_,_,hd⟩ := poly_interval_sound _ _ _ ha _ _ hd
  obtain ⟨_,_,hq⟩ := poly_interval_sound _ _ _ ha _ _ hq
  exact ⟨_,poly_actual_jet k 0 x hk (by simpa using hx) (by simp),hv,hd,hq⟩

theorem psi_monotone : MonotoneOn psi (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro x hx
    exact (trigamma_derivative x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx ⊢
    exact (trigamma_derivative x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(trigamma_derivative x hx).deriv]
    exact tsum_nonneg fun _ => by positivity

def psiInterval (a : Bounds) (n order : ℕ) : Option Bounds := do
  let l ← psiFull a.lo n order
  let h ← psiFull a.hi n order
  pure ⟨l.lo,h.hi⟩

theorem psi_interval_sound (a : Bounds) (x : ℝ) (ha : a.encloses x) (n order : ℕ) (b : Bounds)
    (h : psiInterval a n order = some b) : 0 < x ∧ b.encloses (psi x) := by
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨hlo,hle⟩ := psi_full_sound _ _ _ _ hl
  obtain ⟨hhi,hue⟩ := psi_full_sound _ _ _ _ hu
  have hpos : 0 < (a.lo:ℝ) := by exact_mod_cast hlo
  have hx := hpos.trans_le ha.1
  have hy : 0 < (a.hi:ℝ) := by exact_mod_cast hhi
  exact ⟨hx,hle.1.trans (psi_monotone hpos hx ha.1),(psi_monotone hx hy ha.2).trans hue.2⟩

def psiIntervalJet (a : Bounds) (n order : ℕ) : Option (ScalarJet Bounds) := do
  let v ← psiInterval a n order
  let d ← polyInterval 1 a n
  let h ← polyInterval 2 a n
  pure ⟨v,d,h⟩

theorem psi_interval_jet_sound (a : Bounds) (x : ℝ) (ha : a.encloses x) (n order : ℕ)
    (b : ScalarJet Bounds) (h : psiIntervalJet a n order = some b) :
    ∃ j, IsJet psi x j ∧ b.encloses j := by
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨hx,hv⟩ := psi_interval_sound _ _ ha _ _ _ hv
  obtain ⟨_,_,hd⟩ := poly_interval_sound _ _ _ ha _ _ hd
  obtain ⟨_,_,hq⟩ := poly_interval_sound _ _ _ ha _ _ hq
  exact ⟨_,psi_actual_jet 0 x (by simpa using hx) (by simp),hv,hd,hq⟩

end AxiomADResearch.GammaIntervalJets
