import TrigRangeCertificates
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.Trigonometric

namespace AxiomADResearch.OtherSpecialFunctions
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates TrigRangeCertificates

def logBaseFull (b x : ℚ) (n : ℕ) : Option Bounds := do
  let a ← logAuto x n
  let d ← logAuto b n
  quotient a d

theorem log_base_full_sound (b x : ℚ) (n : ℕ) (v : Bounds) (h : logBaseFull b x n = some v) :
    0 < b ∧ b ≠ 1 ∧ 0 < x ∧ v.encloses (Real.logb b x) := by
  unfold logBaseFull at h
  cases ha : logAuto x n <;> simp [ha] at h
  next a =>
    cases hd : logAuto b n <;> simp [hd] at h
    next d =>
      obtain ⟨hx,he⟩ := log_auto_sound _ _ _ ha
      obtain ⟨hb,hde⟩ := log_auto_sound _ _ _ hd
      obtain ⟨hn,hv⟩ := quotient_sound _ _ _ _ _ he hde h
      refine ⟨hb,?_,hx,hv⟩
      intro e
      subst b
      exact hn (by simp)

def sinhFull (x : ℚ) (n : ℕ) : Option Bounds := do
  let a ← expFull x n
  let b ← expFull (-x) n
  pure (scale (add a (neg b)) (1/2))

theorem sinh_full_sound (x : ℚ) (n : ℕ) (v : Bounds) (h : sinhFull x n = some v) :
    v.encloses (Real.sinh x) := by
  unfold sinhFull at h
  cases ha : expFull x n <;> simp [ha] at h
  next a =>
    cases hb : expFull (-x) n <;> simp [hb] at h
    next b =>
      subst v
      have he := exp_full_sound _ _ _ hb
      push_cast at he
      have hv := scale_sound _ (1/2) _ (add_sound _ _ _ _ (exp_full_sound _ _ _ ha) (neg_sound _ _ he))
      rw [Real.sinh_eq]
      convert hv using 1 <;> push_cast <;> ring

def coshFull (x : ℚ) (n : ℕ) : Option Bounds := do
  let a ← expFull x n
  let b ← expFull (-x) n
  pure (scale (add a b) (1/2))

theorem cosh_full_sound (x : ℚ) (n : ℕ) (v : Bounds) (h : coshFull x n = some v) :
    v.encloses (Real.cosh x) := by
  unfold coshFull at h
  cases ha : expFull x n <;> simp [ha] at h
  next a =>
    cases hb : expFull (-x) n <;> simp [hb] at h
    next b =>
      subst v
      have he := exp_full_sound _ _ _ hb
      push_cast at he
      have hv := scale_sound _ (1/2) _ (add_sound _ _ _ _ (exp_full_sound _ _ _ ha) he)
      rw [Real.cosh_eq]
      convert hv using 1 <;> push_cast <;> ring

/-- Use a nonpositive exponent; no positive-exponent overflow for tanh. -/
def tanhPos (x : ℚ) (n : ℕ) : Option Bounds := do
  let a ← expFull (-(2*x)) n
  quotient (shift (neg a) 1) (shift a 1)

theorem tanh_pos_sound (x : ℚ) (n : ℕ) (v : Bounds) (h : tanhPos x n = some v) :
    v.encloses (Real.tanh x) := by
  unfold tanhPos at h
  cases ha : expFull (-(2*x)) n <;> simp [ha] at h
  next a =>
    have he := exp_full_sound _ _ _ ha
    push_cast at he
    obtain ⟨_,hv⟩ := quotient_sound _ _ _ _ _ (shift_sound _ 1 _ (neg_sound _ _ he)) (shift_sound _ 1 _ he) h
    push_cast at hv
    have heq : Real.tanh (x:ℝ) = (-Real.exp (-(2*(x:ℝ)))+1)/(Real.exp (-(2*(x:ℝ)))+1) := by
      rw [Real.tanh_eq,show -(2*(x:ℝ)) = -(x:ℝ)+ -(x:ℝ) by ring,Real.exp_add]
      have hp := Real.exp_pos (x:ℝ)
      rw [Real.exp_neg]
      field_simp [hp.ne']
      ring
    rwa [heq]

def tanhFull (x : ℚ) (n : ℕ) : Option Bounds :=
  if 0 ≤ x then tanhPos x n else (tanhPos (-x) n).map neg

theorem tanh_full_sound (x : ℚ) (n : ℕ) (v : Bounds) (h : tanhFull x n = some v) :
    v.encloses (Real.tanh x) := by
  unfold tanhFull at h
  split at h
  · exact tanh_pos_sound _ _ _ h
  · cases ha : tanhPos (-x) n <;> simp [ha] at h
    next a =>
      subst v
      have hv := neg_sound _ _ (tanh_pos_sound _ _ _ ha)
      simpa only [Rat.cast_neg,Real.tanh_neg,neg_neg] using hv

end AxiomADResearch.OtherSpecialFunctions
