import StableRangeCertificates
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.ElementaryRangeCertificates
open BinaryRangeReduction StableRangeCertificates

/-- Sign-aware multiplication by an exact scalar (e.g. power exponent). -/
def scale (a : Bounds) (c : ℚ) : Bounds :=
  if 0 ≤ c then ⟨c*a.lo,c*a.hi⟩ else ⟨c*a.hi,c*a.lo⟩

theorem scale_sound (a : Bounds) (c : ℚ) (x : ℝ) (h : a.encloses x) :
    (scale a c).encloses ((c : ℝ)*x) := by
  unfold scale
  split
  next hc =>
    have hcp : 0 ≤ (c : ℝ) := by exact_mod_cast hc
    unfold Bounds.encloses
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left h.1 hcp,mul_le_mul_of_nonneg_left h.2 hcp⟩
  next hc =>
    have hcn : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hc))
    unfold Bounds.encloses
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left h.2 hcn,mul_le_mul_of_nonpos_left h.1 hcn⟩

def expInterval (a : Bounds) (n : Nat) : Option Bounds := do
  let l ← expFull a.lo n
  let u ← expFull a.hi n
  pure ⟨l.lo,u.hi⟩

theorem exp_interval_sound (a b : Bounds) (x : ℝ) (n : Nat) (ha : a.encloses x)
    (h : expInterval a n = some b) : b.encloses (Real.exp x) := by
  unfold expInterval at h
  cases hl : expFull a.lo n <;> simp [hl] at h
  next l =>
    cases hu : expFull a.hi n <;> simp [hu] at h
    next u =>
      subst b
      exact ⟨(exp_full_sound _ _ _ hl).1.trans (Real.exp_monotone ha.1),
        (Real.exp_monotone ha.2).trans (exp_full_sound _ _ _ hu).2⟩

/-- Positive-base real power. General negative-base and zero-base powers
    deliberately need different domain contracts. -/
def powFull (x y : ℚ) (n : Nat) : Option Bounds := do
  let a ← logAuto x n
  expInterval (scale a y) n

theorem pow_full_sound (x y : ℚ) (n : Nat) (b : Bounds) (h : powFull x y n = some b) :
    0 < x ∧ b.encloses ((x : ℝ)^(y : ℝ)) := by
  unfold powFull at h
  cases ha : logAuto x n <;> simp [ha] at h
  next a =>
    obtain ⟨hp,he⟩ := log_auto_sound _ _ _ ha
    have hv := exp_interval_sound _ _ _ n (scale_sound a y _ he) h
    refine ⟨hp,?_⟩
    rw [Real.rpow_def_of_pos (by exact_mod_cast hp),mul_comm]
    exact hv

/-- log(1-exp(x)) for x<0. Subtraction is exact rational (equivalently
    -expm1); the log interval rejects a nonpositive lower endpoint. -/
def log1mExpFull (x : ℚ) (n : Nat) : Option Bounds :=
  if x < 0 then do
    let a ← expm1Full x n
    logInterval (neg a) n
  else none

theorem log1mexp_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : log1mExpFull x n = some b) :
    x < 0 ∧ b.encloses (Real.log (1-Real.exp (x : ℝ))) := by
  unfold log1mExpFull at h
  split at h
  next hx =>
    cases ha : expm1Full x n <;> simp [ha] at h
    next a =>
      have he := neg_sound a _ (expm1_full_sound _ _ _ ha)
      have hh := log_interval_sound _ _ _ n he h
      rw [neg_sub] at hh
      exact ⟨hx,hh⟩
  next _ => contradiction

/-- Exact rational ratio preserves the near-zero logit at x=1/2,
    unlike subtracting two separately enclosed logarithms. -/
def logitFull (x : ℚ) (n : Nat) : Option Bounds :=
  if 0 < x ∧ x < 1 then logAuto (x/(1-x)) n else none

theorem logit_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : logitFull x n = some b) :
    0 < x ∧ x < 1 ∧ b.encloses (Real.log ((x : ℝ)/(1-(x : ℝ)))) := by
  unfold logitFull at h
  split at h
  next hx =>
    have he := (log_auto_sound _ _ _ h).2
    exact ⟨hx.1,hx.2,by simpa only [Rat.cast_div,Rat.cast_sub,Rat.cast_one] using he⟩
  next _ => contradiction

/-- A square-root bracket can be supplied by a native algorithm and checked
    by exact rational comparisons. No assumption on the supplied sqrt. -/
def sqrtBracket (x lo hi : ℚ) : Bool :=
  decide (0 ≤ x ∧ 0 ≤ lo ∧ lo ≤ hi ∧ lo^2 ≤ x ∧ x ≤ hi^2)

theorem sqrt_bracket_sound (x lo hi : ℚ) (h : sqrtBracket x lo hi = true) :
    0 ≤ x ∧ (⟨lo,hi⟩ : Bounds).encloses (Real.sqrt (x : ℝ)) := by
  have hq : 0 ≤ x ∧ 0 ≤ lo ∧ lo ≤ hi ∧ lo^2 ≤ x ∧ x ≤ hi^2 := by simpa [sqrtBracket] using h
  obtain ⟨hx,hl,hle,hs,hh⟩ := hq
  have hxr : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hlr : 0 ≤ (lo : ℝ) := by exact_mod_cast hl
  have hhr : 0 ≤ (hi : ℝ) := by exact_mod_cast hl.trans hle
  have hls : (lo : ℝ)^2 ≤ (x : ℝ) := by exact_mod_cast hs
  have hhs : (x : ℝ) ≤ (hi : ℝ)^2 := by exact_mod_cast hh
  have hp := Real.sq_sqrt hxr
  have hn := Real.sqrt_nonneg (x : ℝ)
  exact ⟨hx,by
    constructor <;> dsimp <;> nlinarith⟩

def sqrtAccept (x lo hi reported tol : ℚ) : Bool :=
  sqrtBracket x lo hi && (⟨lo,hi⟩ : Bounds).accept reported tol

theorem sqrt_accept_sound (x lo hi reported tol : ℚ) (h : sqrtAccept x lo hi reported tol = true) :
    0 ≤ x ∧ |(reported : ℝ)-Real.sqrt (x : ℝ)| ≤ (tol : ℝ) := by
  have hq : sqrtBracket x lo hi = true ∧ (⟨lo,hi⟩ : Bounds).accept reported tol = true := by
    simpa [sqrtAccept] using h
  obtain ⟨hb,ha⟩ := hq
  obtain ⟨hx,he⟩ := sqrt_bracket_sound x lo hi hb
  exact ⟨hx,Bounds.accept_sound _ _ _ _ he ha⟩

end AxiomADResearch.ElementaryRangeCertificates
