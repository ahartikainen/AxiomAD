import OtherSpecialFunctions
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh

namespace AxiomADResearch.InverseHyperbolicCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates

/-- The nonnegative branch avoids the cancellation in x + sqrt(1+x^2)
    when x is large and negative. The square-root bracket is checked. -/
def asinhPos (x lo hi : ℚ) (n : ℕ) : Option Bounds :=
  if 0 ≤ x ∧ sqrtBracket (1+x^2) lo hi = true then
    logInterval (shift ⟨lo,hi⟩ x) n
  else none

theorem asinh_pos_sound (x lo hi : ℚ) (n : ℕ) (b : Bounds) (h : asinhPos x lo hi n = some b) :
    b.encloses (Real.arsinh (x:ℝ)) := by
  unfold asinhPos at h
  split at h
  next hx =>
    have he := (sqrt_bracket_sound _ _ _ hx.2).2
    push_cast at he
    have hb := log_interval_sound _ _ _ n (shift_sound _ x _ he) h
    unfold Real.arsinh
    rw [add_comm]
    exact hb
  next _ => contradiction

def asinhFull (x lo hi : ℚ) (n : ℕ) : Option Bounds :=
  if 0 ≤ x then asinhPos x lo hi n else (asinhPos (-x) lo hi n).map neg

theorem asinh_full_sound (x lo hi : ℚ) (n : ℕ) (b : Bounds) (h : asinhFull x lo hi n = some b) :
    b.encloses (Real.arsinh (x:ℝ)) := by
  unfold asinhFull at h
  split at h
  · exact asinh_pos_sound _ _ _ _ _ h
  · cases ha : asinhPos (-x) lo hi n <;> simp [ha] at h
    next a =>
      subst b
      have he := neg_sound _ _ (asinh_pos_sound _ _ _ _ _ ha)
      simpa only [Rat.cast_neg,Real.arsinh_neg,neg_neg] using he

def acoshFull (x lo hi : ℚ) (n : ℕ) : Option Bounds :=
  if 1 ≤ x ∧ sqrtBracket (x^2-1) lo hi = true then
    logInterval (shift ⟨lo,hi⟩ x) n
  else none

theorem acosh_full_sound (x lo hi : ℚ) (n : ℕ) (b : Bounds) (h : acoshFull x lo hi n = some b) :
    1 ≤ x ∧ b.encloses (Real.arcosh (x:ℝ)) := by
  unfold acoshFull at h
  split at h
  next hx =>
    have he := (sqrt_bracket_sound _ _ _ hx.2).2
    push_cast at he
    have hb := log_interval_sound _ _ _ n (shift_sound _ x _ he) h
    refine ⟨hx.1,?_⟩
    unfold Real.arcosh
    rw [add_comm]
    exact hb
  next _ => contradiction

/-- Exact rational ratio avoids cancellation in subtracting two logarithms. -/
def atanhFull (x : ℚ) (n : ℕ) : Option Bounds :=
  if -1 < x ∧ x < 1 then (logAuto ((1+x)/(1-x)) n).map (fun b => scale b (1/2)) else none

theorem atanh_full_sound (x : ℚ) (n : ℕ) (b : Bounds) (h : atanhFull x n = some b) :
    -1 < x ∧ x < 1 ∧ b.encloses (Real.artanh (x:ℝ)) := by
  unfold atanhFull at h
  split at h
  next hx =>
    cases ha : logAuto ((1+x)/(1-x)) n <;> simp [ha] at h
    next a =>
      subst b
      have he := (log_auto_sound _ _ _ ha).2
      have hb := scale_sound _ (1/2) _ he
      push_cast at hb
      refine ⟨hx.1,hx.2,?_⟩
      rw [Real.artanh_eq_half_log (show (x:ℝ) ∈ Set.Icc (-1) 1 from ⟨by exact_mod_cast hx.1.le,by exact_mod_cast hx.2.le⟩)]
      simpa only [one_div] using hb
  next _ => contradiction

/-- Exact first derivative contracts, excluding the singular endpoint. -/
theorem asinh_derivative (x : ℝ) : HasDerivAt Real.arsinh (Real.sqrt (1+x^2))⁻¹ x :=
  Real.hasDerivAt_arsinh x

theorem acosh_derivative (x : ℝ) (hx : 1 < x) : HasDerivAt Real.arcosh (Real.sqrt (x^2-1))⁻¹ x :=
  Real.hasDerivAt_arcosh hx

end AxiomADResearch.InverseHyperbolicCertificates
