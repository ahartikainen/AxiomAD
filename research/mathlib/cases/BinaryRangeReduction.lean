import SpecialFunctionCertificate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.BinaryRangeReduction
set_option maxRecDepth 4096
open SpecialFunctionCertificate

/-- Exact rational enclosing interval. Endpoint arithmetic is exact, not f64. -/
structure Bounds where
  lo : ℚ
  hi : ℚ
  deriving Repr

def Bounds.encloses (b : Bounds) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def Bounds.around (c e : ℚ) : Bounds := ⟨c-e,c+e⟩

theorem around_sound (c e : ℚ) (x : ℝ) (h : |x-(c : ℝ)| ≤ (e : ℝ)) :
    (Bounds.around c e).encloses x := by
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp h
  unfold Bounds.encloses Bounds.around
  push_cast
  exact ⟨by linarith,by linarith⟩

def Bounds.accept (b : Bounds) (reported tol : ℚ) : Bool :=
  decide (0 ≤ tol ∧ reported-tol ≤ b.lo ∧ b.hi ≤ reported+tol)

theorem Bounds.accept_sound (b : Bounds) (x : ℝ) (reported tol : ℚ)
    (hx : b.encloses x) (h : b.accept reported tol = true) :
    |(reported : ℝ)-x| ≤ (tol : ℝ) := by
  have hq : 0 ≤ tol ∧ reported-tol ≤ b.lo ∧ b.hi ≤ reported+tol := by simpa [Bounds.accept] using h
  have hl : (reported : ℝ)-(tol : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hq.2.1
  have hu : (b.hi : ℝ) ≤ (reported : ℝ)+(tol : ℝ) := by exact_mod_cast hq.2.2
  exact abs_sub_le_iff.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

def log2Bounds (n : Nat) : Bounds := Bounds.around (logApprox 2 n) (logRadius 2 n)

theorem log2_sound (n : Nat) : (log2Bounds n).encloses (Real.log 2) := by
  apply around_sound
  simpa only [Rat.cast_ofNat] using log_error 2 n (by norm_num)

/-- `2^k` scales exactly in the rational checker, including negative k. -/
theorem exp_identity (x : ℝ) (k : ℤ) :
    Real.exp x = (2 : ℝ)^k * Real.exp (x-(k : ℝ)*Real.log 2) := by
  have hp : (0 : ℝ) < 2^k := by positivity
  rw [← Real.log_zpow, Real.exp_sub, Real.exp_log hp]
  field_simp

/-- The subtraction error from approximating log(2) is included in both
    endpoint arguments. The sign of the integer reduction index is immaterial. -/
def residual (x : ℚ) (k : ℤ) (n : Nat) : Bounds :=
  Bounds.around (x-(k : ℚ)*logApprox 2 n) (|(k : ℚ)| *logRadius 2 n)

theorem residual_sound (x : ℚ) (k : ℤ) (n : Nat) :
    (residual x k n).encloses ((x : ℝ)-(k : ℝ)*Real.log 2) := by
  apply around_sound
  push_cast
  have h := log_error 2 n (by norm_num)
  rw [Rat.cast_ofNat] at h
  rw [show (x : ℝ)-(k : ℝ)*Real.log 2-((x : ℝ)-(k : ℝ)*(logApprox 2 n : ℝ)) =
    -(k : ℝ)*(Real.log 2-(logApprox 2 n : ℝ)) by ring,abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- Certificate checks both reduced endpoints and rejects an invalid witness.
    No unproved claim about the accuracy of a native range reducer is needed. -/
def expReduced (x : ℚ) (k : ℤ) (logTerms expTerms : Nat) : Option Bounds :=
  let r := residual x k logTerms
  if |r.lo| ≤ 1 ∧ |r.hi| ≤ 1 ∧ 0 < expTerms then
    some ⟨max 0 ((2 : ℚ)^k*(expApprox r.lo expTerms-expRadius r.lo expTerms)),
      (2 : ℚ)^k*(expApprox r.hi expTerms+expRadius r.hi expTerms)⟩
  else none

theorem exp_reduced_sound (x : ℚ) (k : ℤ) (l n : Nat) (b : Bounds)
    (h : expReduced x k l n = some b) : b.encloses (Real.exp (x : ℝ)) := by
  unfold expReduced at h
  dsimp only at h
  split at h
  next hg =>
    cases h
    have hl := (around_sound _ _ _ (exp_error _ n hg.1 hg.2.2)).1
    have hu := (around_sound _ _ _ (exp_error _ n hg.2.1 hg.2.2)).2
    have hr := residual_sound x k l
    unfold Bounds.around at hl hu
    push_cast at hl hu
    unfold Bounds.encloses
    push_cast
    rw [exp_identity (x : ℝ) k]
    constructor
    · apply max_le (by positivity)
      exact mul_le_mul_of_nonneg_left (hl.trans (Real.exp_monotone hr.1)) (by positivity)
    · exact mul_le_mul_of_nonneg_left ((Real.exp_monotone hr.2).trans hu) (by positivity)
  next _ => contradiction

/-- Nearest integer to the ratio using the independently computed rational
    log(2) approximation, not the native library. -/
def expIndex (x : ℚ) (n : Nat) : ℤ := ⌊x / logApprox 2 n + 1/2⌋

theorem nearest_residual (x c : ℚ) (hc : 0 < c) :
    |x-(⌊x/c+1/2⌋ : ℤ)*c| ≤ c/2 := by
  have h₁ := Int.floor_le (x/c+1/2)
  have h₂ := Int.lt_floor_add_one (x/c+1/2)
  have h₃ := mul_le_mul_of_nonneg_right h₁ hc.le
  have h₄ := mul_le_mul_of_nonneg_right h₂.le hc.le
  rw [add_mul,div_mul_cancel₀ _ hc.ne'] at h₃ h₄
  rw [add_mul,one_mul] at h₄
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The arithmetic guard is independent of the particular reducer. -/
theorem residual_guard_core (x c d k : ℚ) (hx : |x| ≤ 1024)
    (hc : 1/2 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1/10000)
    (hr : |x-k*c| ≤ c/2) :
    |x-k*c- |k| * d| ≤ 1 ∧ |x-k*c+ |k| * d| ≤ 1 := by
  have hc' : 0 < c := by linarith only [hc.1]
  have ht : |k| * c ≤ |x| + c/2 := by
    calc
      |k| * c = |k*c| := by rw [abs_mul,abs_of_nonneg hc'.le]
      _ = |x-(x-k*c)| := by ring_nf
      _ ≤ |x| + |x-k*c| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le x (0 : ℚ) (x-k*c)
      _ ≤ |x| + c/2 := add_le_add le_rfl hr
  have hk : |k| ≤ 2049 := by
    have h := mul_le_mul_of_nonneg_left hc.1 (abs_nonneg k)
    linarith only [hx,hc.2,ht,h]
  have he : |k| * d ≤ (2049/10000 : ℚ) := by
    have h := mul_le_mul hk hd.2 hd.1 (by norm_num : (0 : ℚ) ≤ 2049)
    linarith only [h]
  have hp : 0 ≤ |k| * d := mul_nonneg (abs_nonneg _) hd.1
  constructor
  · calc
      _ ≤ |x-k*c| + |(|k| * d)| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (x-k*c) (-(|k| * d))
      _ ≤ 1 := by rw [abs_of_nonneg hp]; linarith only [hr,he,hc.2]
  · calc
      _ ≤ |x-k*c| + |(|k| * d)| := abs_add_le _ _
      _ ≤ 1 := by rw [abs_of_nonneg hp]; linarith only [hr,he,hc.2]

/-- Uniform guarantee for the useful binary64 input range. -/
theorem exp_guard (x : ℚ) (l : Nat) (hx : |x| ≤ 1024)
    (hc : 1/2 ≤ logApprox 2 l ∧ logApprox 2 l ≤ 1)
    (hd : 0 ≤ logRadius 2 l ∧ logRadius 2 l ≤ 1/10000) :
    |(residual x (expIndex x l) l).lo| ≤ 1 ∧ |(residual x (expIndex x l) l).hi| ≤ 1 := by
  exact residual_guard_core x _ _ _ hx hc hd
    (nearest_residual x _ (by linarith only [hc.1]))

/-- Fix log2 precision independently of the exp polynomial order. -/
def expAuto (x : ℚ) (n : Nat) : Option Bounds := expReduced x (expIndex x 24) 24 n

theorem log2_constants : 1/2 ≤ logApprox 2 24 ∧ logApprox 2 24 ≤ 1 ∧
    0 ≤ logRadius 2 24 ∧ logRadius 2 24 ≤ 1/10000 := by norm_num [logApprox,logRadius,logArg,Finset.sum_range_succ]

theorem exp_auto_total (x : ℚ) (n : Nat) (hx : |x| ≤ 1024) (hn : 0 < n) :
    ∃ b, expAuto x n = some b := by
  obtain ⟨hc₁,hc₂,hd₁,hd₂⟩ := log2_constants
  obtain ⟨hl,hh⟩ := exp_guard x 24 hx ⟨hc₁,hc₂⟩ ⟨hd₁,hd₂⟩
  unfold expAuto expReduced
  dsimp only
  split
  next _ => exact ⟨_,rfl⟩
  next hf => exact False.elim (hf ⟨hl,hh,hn⟩)

theorem exp_auto_sound (x : ℚ) (n : Nat) (b : Bounds) (h : expAuto x n = some b) :
    b.encloses (Real.exp (x : ℝ)) := exp_reduced_sound _ _ _ _ _ h

/-- Exact integer exponent for positive rational x. A mantissa in (1/2,2)
    suffices, so no additional correction step is needed. Near one use k=0
    to preserve the tiny log1p argument. -/
def logIndex (x : ℚ) : ℤ :=
  if 1/2 ≤ x ∧ x ≤ 2 then 0 else (x.num.natAbs.log2 : ℤ)-(x.den.log2 : ℤ)

def mantissa (x : ℚ) (k : ℤ) : ℚ := x/(2 : ℚ)^k

theorem mantissa_range (x : ℚ) (hx : 0 < x) :
    1/2 ≤ mantissa x (logIndex x) ∧ mantissa x (logIndex x) ≤ 2 := by
  unfold logIndex
  split
  next h => simpa [mantissa] using h
  next _ =>
    have hp : 0 < x.num := Rat.num_pos.mpr hx
    let p := x.num.natAbs
    let q := x.den
    have hpn : p ≠ 0 := by dsimp [p]; omega
    have hqn : q ≠ 0 := (Rat.den_pos x).ne'
    have hp₁ : (2 : ℚ)^p.log2 ≤ (p : ℚ) := by exact_mod_cast Nat.log2_self_le hpn
    have hp₂ : (p : ℚ) < 2^p.log2*2 := by
      rw [← pow_succ]
      exact_mod_cast Nat.lt_log2_self (n := p)
    have hq₁ : (2 : ℚ)^q.log2 ≤ (q : ℚ) := by exact_mod_cast Nat.log2_self_le hqn
    have hq₂ : (q : ℚ) < 2^q.log2*2 := by
      rw [← pow_succ]
      exact_mod_cast Nat.lt_log2_self (n := q)
    have hxp : x = (p : ℚ)/(q : ℚ) := by
      rw [← Rat.num_div_den x]
      congr 1
      dsimp [p]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp.le]
    change 1/2 ≤ mantissa x ((p.log2 : ℤ)-(q.log2 : ℤ)) ∧
      mantissa x ((p.log2 : ℤ)-(q.log2 : ℤ)) ≤ 2
    have hpp : 0 < (2 : ℚ)^p.log2 := by positivity
    have hqp : 0 < (2 : ℚ)^q.log2 := by positivity
    have hqpos : (0 : ℚ) < q := by exact_mod_cast Rat.den_pos x
    have hm : mantissa x ((p.log2 : ℤ)-(q.log2 : ℤ)) =
        ((p : ℚ)*2^q.log2)/((q : ℚ)*2^p.log2) := by
      unfold mantissa
      rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),zpow_natCast,zpow_natCast]
      calc
        _ = ((p : ℚ)/(q : ℚ))/(2^p.log2/2^q.log2) := congrArg (fun z : ℚ => z / (2^p.log2/2^q.log2)) hxp
        _ = _ := by field_simp
    rw [hm]
    constructor
    · apply (le_div_iff₀ (mul_pos hqpos hpp)).mpr
      have ha := mul_le_mul_of_nonneg_right hp₁ hqp.le
      have hb := mul_le_mul_of_nonneg_right hq₂.le hpp.le
      nlinarith only [ha,hb]
    · apply (div_le_iff₀ (mul_pos hqpos hpp)).mpr
      have ha := mul_le_mul_of_nonneg_right hp₂.le hqp.le
      have hb := mul_le_mul_of_nonneg_right hq₁ hpp.le
      nlinarith only [ha,hb]

theorem log_identity (x : ℝ) (k : ℤ) (hx : 0 < x) :
    Real.log x = (k : ℝ)*Real.log 2+Real.log (x/(2 : ℝ)^k) := by
  rw [Real.log_div hx.ne' (by positivity),Real.log_zpow]
  ring

/-- Logarithm enclosure using a bounded mantissa and independently bounded
    log(2). The absolute error of the constant is scaled by |k|. -/
def logReduced (x : ℚ) (k : ℤ) (n : Nat) : Bounds :=
  Bounds.around ((k : ℚ)*logApprox 2 n+logApprox (mantissa x k) n)
    (|(k : ℚ)| *logRadius 2 n+logRadius (mantissa x k) n)

theorem log_reduced_sound (x : ℚ) (k : ℤ) (n : Nat) (hx : 0 < x) :
    (logReduced x k n).encloses (Real.log (x : ℝ)) := by
  have hm : 0 < mantissa x k := by unfold mantissa; positivity
  have h₂ := log_error 2 n (by norm_num)
  rw [Rat.cast_ofNat] at h₂
  have h := log_error (mantissa x k) n hm
  unfold logReduced
  apply around_sound
  push_cast
  rw [log_identity _ k (by exact_mod_cast hx)]
  have hcast : (mantissa x k : ℝ) = (x : ℝ)/(2 : ℝ)^k := by unfold mantissa; push_cast; rfl
  rw [← hcast]
  rw [show (k : ℝ)*Real.log 2+Real.log (mantissa x k : ℝ)-
      ((k : ℝ)*(logApprox 2 n : ℝ)+(logApprox (mantissa x k) n : ℝ)) =
      (k : ℝ)*(Real.log 2-(logApprox 2 n : ℝ))+
      (Real.log (mantissa x k : ℝ)-(logApprox (mantissa x k) n : ℝ)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)) h

def logAuto (x : ℚ) (n : Nat) : Option Bounds :=
  if 0 < x then some (logReduced x (logIndex x) n) else none

theorem log_auto_sound (x : ℚ) (n : Nat) (b : Bounds) (h : logAuto x n = some b) :
    0 < x ∧ b.encloses (Real.log (x : ℝ)) := by
  unfold logAuto at h
  split at h
  next hx => cases h; exact ⟨hx,log_reduced_sound _ _ _ hx⟩
  next _ => contradiction

theorem log_auto_total (x : ℚ) (n : Nat) (hx : 0 < x) : ∃ b, logAuto x n = some b := by
  exact ⟨logReduced x (logIndex x) n,by simp [logAuto,hx]⟩

/-- The transformed mantissa always has |z| <= 1/3, even below one. -/
theorem log_arg_bound (m : ℚ) (hm : 1/2 ≤ m ∧ m ≤ 2) : |logArg m| ≤ 1/3 := by
  unfold logArg
  have hp : 0 < m+1 := by linarith [hm.1]
  apply abs_le.mpr
  constructor
  · rw [le_div_iff₀ hp]; linarith [hm.1]
  · rw [div_le_iff₀ hp]; linarith [hm.2]

/-- Uniform series tail, independent of the exponent of the original input. -/
theorem log_radius_uniform (m : ℚ) (n : Nat) (hm : 1/2 ≤ m ∧ m ≤ 2) :
    logRadius m n ≤ (9/4 : ℚ)*(1/3)^(2*n+1) := by
  have hz := log_arg_bound m hm
  have hsq : (logArg m)^2 ≤ (1/3 : ℚ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have hd : (8/9 : ℚ) ≤ 1-(logArg m)^2 := by linarith only [hsq]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hz (2*n+1)
  unfold logRadius
  calc
    _ ≤ 2*(1/3)^(2*n+1)/(1-(logArg m)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by linarith only [hd])
    _ ≤ 2*(1/3)^(2*n+1)/(8/9) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _ = _ := by ring

/-- Rational constants with audited proof, used only for safe coarse tails. -/
theorem log_two_limits : (6931/10000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 6932/10000 := by
  have h := log2_sound 8
  have hl : (6931/10000 : ℚ) ≤ (log2Bounds 8).lo := by
    norm_num [log2Bounds,Bounds.around,logApprox,logRadius,logArg,Finset.sum_range_succ]
  have hu : (log2Bounds 8).hi ≤ (6932/10000 : ℚ) := by
    norm_num [log2Bounds,Bounds.around,logApprox,logRadius,logArg,Finset.sum_range_succ]
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hl' hu'
  exact ⟨hl'.trans h.1,h.2.trans hu'⟩

/-- Work with symbolic exponents to avoid expanding large powers in proofs. -/
theorem exp_above_pow (x : ℝ) (k : ℤ) (h : (k : ℝ)*Real.log 2 < x) :
    (2 : ℝ)^k < Real.exp x := by
  have hp : (0 : ℝ) < (2 : ℝ)^k := zpow_pos (by norm_num) _
  apply (Real.log_lt_iff_lt_exp hp).mp
  rwa [Real.log_zpow]

theorem exp_below_pow (x : ℝ) (k : ℤ) (h : x ≤ (k : ℝ)*Real.log 2) :
    Real.exp x ≤ (2 : ℝ)^k := by
  have hp : (0 : ℝ) < (2 : ℝ)^k := zpow_pos (by norm_num) _
  apply (Real.le_log_iff_exp_le hp).mp
  rwa [Real.log_zpow]

/-- At x >= 710 the real result exceeds 2^1024 (hence all finite binary64
    magnitudes). This is not a proof of hardware overflow-mode behavior. -/
theorem exp_overflow_tail (x : ℝ) (k : ℤ) (hk : k ≤ 1024) (hx : 710 ≤ x) :
    (2 : ℝ)^k < Real.exp x := by
  have hk' : (k : ℝ) ≤ 1024 := by exact_mod_cast hk
  have hl : 0 ≤ Real.log 2 := by linarith only [log_two_limits.1]
  apply exp_above_pow
  have h := mul_le_mul_of_nonneg_right hk' hl
  linarith only [h,log_two_limits.2,hx]

/-- At x <= -746 the true result is below half the smallest subnormal.
    Returning zero has the indicated absolute error (for any more negative x). -/
theorem exp_zero_tail (x : ℝ) (hx : x ≤ -746) :
    Real.exp x ≤ (2 : ℝ)^(-1075 : ℤ) := by
  apply exp_below_pow
  change x ≤ (-1075 : ℝ)*Real.log 2
  linarith only [log_two_limits.2,hx]

/-- Useful full binary64 input domain: extreme positive values have no
    finite result under the exact-real specification; extreme negative
    values use a certified enclosure without enormous rational exponents. -/
def expFull (x : ℚ) (n : Nat) : Option Bounds :=
  if x ≤ -746 then some ⟨0,(2 : ℚ)^(-1075 : ℤ)⟩
  else if 710 ≤ x then none else expAuto x n

theorem exp_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : expFull x n = some b) :
    b.encloses (Real.exp (x : ℝ)) := by
  unfold expFull at h
  split at h
  next hx =>
    cases h
    unfold Bounds.encloses
    simp only [Rat.cast_zero,Rat.cast_zpow,Rat.cast_ofNat]
    exact ⟨(Real.exp_pos _).le,exp_zero_tail _ (by exact_mod_cast hx)⟩
  next _ =>
    split at h
    next _ => contradiction
    next _ => exact exp_auto_sound _ _ _ h

theorem exp_full_total (x : ℚ) (n : Nat) (hx : x < 710) (hn : 0 < n) :
    ∃ b, expFull x n = some b := by
  unfold expFull
  split
  next _ => exact ⟨_,rfl⟩
  next hlow =>
    split
    next hhigh => exact False.elim (not_le_of_gt hx hhigh)
    next _ =>
      apply exp_auto_total _ _ _ hn
      exact abs_le.mpr ⟨by linarith only [lt_of_not_ge hlow],by linarith only [hx]⟩

theorem exp_full_overflow (x : ℚ) (n : Nat) (hx : 710 ≤ x) :
    expFull x n = none ∧ ∀ k : ℤ, k ≤ 1024 → (2 : ℝ)^k < Real.exp (x : ℝ) := by
  have hn : ¬ x ≤ -746 := by linarith only [hx]
  constructor
  · unfold expFull
    split
    next h => exact False.elim (hn h)
    next _ => rfl
  · intro k hk
    exact exp_overflow_tail (x : ℝ) k hk (by exact_mod_cast hx)

/-- Increasing the log2 series order beyond eight preserves the central
    range guard; the constant error can be reduced independently of n. -/
theorem log2_constants_of_ge (l : Nat) (hl : 8 ≤ l) :
    1/2 ≤ logApprox 2 l ∧ logApprox 2 l ≤ 1 ∧
      0 ≤ logRadius 2 l ∧ logRadius 2 l ≤ 1/10000 := by
  have hrad := log_radius_uniform 2 l (by norm_num)
  have hpow : (1/3 : ℚ)^(2*l+1) ≤ (1/3 : ℚ)^17 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℚ) ≤ 9/4)
  have hd : logRadius 2 l ≤ 1/10000 := by
    apply hrad.trans (hmul.trans _)
    norm_num
  have hn : 0 ≤ logRadius 2 l := by
    unfold logRadius
    have he : logArg 2 = 1/3 := by norm_num [logArg]
    rw [he]
    positivity
  have hd' := (Rat.cast_le (K := ℝ)).mpr hd
  push_cast at hd'
  have h := log2_sound l
  unfold log2Bounds Bounds.around Bounds.encloses at h
  push_cast at h
  have hc₁ : (1/2 : ℝ) ≤ (logApprox 2 l : ℝ) := by linarith only [h.2,log_two_limits.1,hd']
  have hc₂ : (logApprox 2 l : ℝ) ≤ 1 := by linarith only [h.1,log_two_limits.2,hd']
  have hq : ((1/2 : ℚ) : ℝ) ≤ (logApprox 2 l : ℝ) := by push_cast; exact hc₁
  exact ⟨Rat.cast_le.mp hq,by exact_mod_cast hc₂,hn,hd⟩

def expAutoPrec (x : ℚ) (l n : Nat) : Option Bounds := expReduced x (expIndex x l) l n

theorem exp_auto_prec_total (x : ℚ) (l n : Nat) (hx : |x| ≤ 1024) (hl : 8 ≤ l) (hn : 0 < n) :
    ∃ b, expAutoPrec x l n = some b := by
  obtain ⟨hc₁,hc₂,hd₁,hd₂⟩ := log2_constants_of_ge l hl
  obtain ⟨ha,hb⟩ := exp_guard x l hx ⟨hc₁,hc₂⟩ ⟨hd₁,hd₂⟩
  unfold expAutoPrec expReduced
  dsimp only
  split
  next _ => exact ⟨_,rfl⟩
  next hf => exact False.elim (hf ⟨ha,hb,hn⟩)

theorem exp_auto_prec_sound (x : ℚ) (l n : Nat) (b : Bounds) (h : expAutoPrec x l n = some b) :
    b.encloses (Real.exp (x : ℝ)) := exp_reduced_sound _ _ _ _ _ h

end AxiomADResearch.BinaryRangeReduction
