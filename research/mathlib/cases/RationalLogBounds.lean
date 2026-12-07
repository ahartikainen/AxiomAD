module
public import IntervalConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace AxiomADResearch.RationalLogBounds
open RationalQuadrature IntervalConvergence Filter Set
open scoped BigOperators Topology
set_option maxHeartbeats 800000

/-! Port the previously checked round-18 log reduction to the module-mode
    interval representation used since round 29. The ported theorems are
    not independent mathematical discoveries. -/
def around (c e : ℚ) : Interval := ⟨c-e,c+e⟩

theorem around_sound (c e : ℚ) (x : ℝ) (h : |x-(c:ℝ)| ≤ (e:ℝ)) :
    Encloses (around c e) x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold around Encloses
  push_cast
  exact ⟨by linarith,by linarith⟩

/-- The transformation (x-1)/(x+1) reduces every positive rational log
    argument to the convergent odd-power series on (-1,1). -/
def logArg (x : ℚ) : ℚ := (x-1)/(x+1)

def logApprox (x : ℚ) (n : Nat) : ℚ :=
  2 * ∑ i ∈ Finset.range n, (logArg x)^(2*i+1)/(2*(i : ℚ)+1)

def logRadius (x : ℚ) (n : Nat) : ℚ :=
  2*|logArg x|^(2*n+1)/(1-(logArg x)^2)

theorem log_argument (x : ℝ) (hx : 0 < x) : |(x-1)/(x+1)| < 1 := by
  apply abs_lt.mpr
  constructor
  · rw [lt_div_iff₀ (by positivity : 0 < x+1)]; linarith
  · rw [div_lt_iff₀ (by positivity : 0 < x+1)]; linarith

theorem log_ratio (x : ℝ) (hx : 0 < x) :
    (1+(x-1)/(x+1))/(1-(x-1)/(x+1)) = x := by
  have h : x+1 ≠ 0 := by positivity
  have he : 1-(x-1)/(x+1) = 2/(x+1) := by field_simp; ring
  rw [he]
  field_simp
  ring

theorem log_error (x : ℚ) (n : Nat) (hx : 0 < x) :
    |Real.log (x : ℝ) - (logApprox x n : ℝ)| ≤ (logRadius x n : ℝ) := by
  have hp : 0 < (x : ℝ) := by exact_mod_cast hx
  let t : ℝ := ((x : ℝ)-1)/((x : ℝ)+1)
  have ht : |t| < 1 := log_argument _ hp
  have h := Real.sum_range_sub_log_div_le ht n
  rw [show (1+t)/(1-t) = (x : ℝ) from log_ratio _ hp] at h
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have he : (logApprox x n : ℝ) = 2*∑ i ∈ Finset.range n, t^(2*i+1)/(2*(i : ℝ)+1) := by
    simp only [logApprox,logArg]
    push_cast
    rfl
  have hr : (logRadius x n : ℝ) = 2* (|t|^(2*n+1)/(1-t^2)) := by
    simp only [logRadius,logArg]
    push_cast
    ring
  rw [he,hr]
  have he2 : Real.log (x : ℝ) - 2*(∑ i ∈ Finset.range n, t^(2*i+1)/(2*(i : ℝ)+1)) =
      2*(1/2*Real.log (x : ℝ) - ∑ i ∈ Finset.range n, t^(2*i+1)/(2*(i : ℝ)+1)) := by ring
  rw [he2,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  convert h2 using 1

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
def logReduced (x : ℚ) (k : ℤ) (n : Nat) : Interval :=
  around ((k : ℚ)*logApprox 2 n+logApprox (mantissa x k) n)
    (|(k : ℚ)| *logRadius 2 n+logRadius (mantissa x k) n)

theorem log_reduced_sound (x : ℚ) (k : ℤ) (n : Nat) (hx : 0 < x) :
    Encloses (logReduced x k n) (Real.log (x : ℝ)) := by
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


def logPoint (x : ℚ) (n : ℕ) : Interval := logReduced x (logIndex x) n

theorem log_point_sound (x : ℚ) (n : ℕ) (hx : 0 < x) :
    Encloses (logPoint x n) (Real.log x) := log_reduced_sound _ _ _ hx

theorem log_width_bound (x : ℚ) (n : ℕ) (hx : 0 < x) :
    width (logPoint x n) ≤ 2*(|(logIndex x:ℚ)|+1)*(9/4)*(1/3:ℚ)^(2*n+1) := by
  have hm := mantissa_range x hx
  have h1 := log_radius_uniform 2 n (by norm_num)
  have h2 := log_radius_uniform (mantissa x (logIndex x)) n hm
  unfold width logPoint logReduced around
  dsimp
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (logIndex x:ℚ))
  linarith

theorem log_point_tight (x : ℚ) (hx : 0 < x) :
    Tight atTop (logPoint x) (Real.log x) := by
  apply tight_of_width atTop _ (fun _ => Real.log x) _ tendsto_const_nhds
  · exact Eventually.of_forall fun n => log_point_sound x n hx
  · let c : ℝ := 2*(|(logIndex x:ℝ)|+1)*(9/4)
    have hp : Tendsto (fun n : ℕ => (1/3:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hq : Tendsto (fun n : ℕ => (1/3:ℝ)^(2*n+1)) atTop (𝓝 0) :=
      hp.comp (tendsto_atTop_atTop.mpr fun k => ⟨k,fun n hn => by omega⟩)
    have hr : Tendsto (fun n : ℕ => c*(1/3:ℝ)^(2*n+1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hq.const_mul c
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    · exact Eventually.of_forall fun n => by exact_mod_cast width_nonneg _ _ (log_point_sound x n hx)
    · exact Eventually.of_forall fun n => by
        have h := log_width_bound x n hx
        have h' := (Rat.cast_le (K := ℝ)).mpr h
        push_cast at h'
        simpa [c] using h'

/-- Endpoint monotonicity on the positive interval. No totalized log at
    zero or negative arguments is accepted. -/
def logInterval (a : Interval) (n : ℕ) : Option Interval :=
  if 0 < a.lo then some ⟨(logPoint a.lo n).lo,(logPoint a.hi n).hi⟩ else none

theorem log_interval_sound (a : Interval) (x : ℝ) (n : ℕ) (b : Interval)
    (ha : Encloses a x) (h : logInterval a n = some b) : 0 < x ∧ Encloses b (Real.log x) := by
  unfold logInterval at h
  split at h
  next hp =>
    cases h
    have hl : 0 < (a.lo:ℝ) := by exact_mod_cast hp
    have hx := hl.trans_le ha.1
    have hh : 0 < a.hi := by exact_mod_cast hx.trans_le ha.2
    exact ⟨hx, (log_point_sound a.lo n hp).1.trans (Real.log_le_log hl ha.1),
      (Real.log_le_log hx ha.2).trans (log_point_sound a.hi n hh).2⟩
  next _ => contradiction

/-- A signed reciprocal and absolute-value enclosure that require the
    whole interval to be separated from zero. -/
def excludesZero (a : Interval) : Bool := decide (0 < a.lo ∨ a.hi < 0)

theorem excludes_zero_sound (a : Interval) (x : ℝ) (ha : Encloses a x)
    (h : excludesZero a = true) : x ≠ 0 := by
  rcases (of_decide_eq_true h) with hp | hn
  · have hl : 0 < (a.lo:ℝ) := by exact_mod_cast hp
    exact (hl.trans_le ha.1).ne'
  · have hh : (a.hi:ℝ) < 0 := by exact_mod_cast hn
    exact (ha.2.trans_lt hh).ne

def signedInv (a : Interval) : Option Interval :=
  if excludesZero a then some (positiveInv a) else none

theorem signed_inv_sound (a b : Interval) (x : ℝ) (ha : Encloses a x)
    (h : signedInv a = some b) : x ≠ 0 ∧ Encloses b (1/x) := by
  unfold signedInv at h
  split at h
  next hg =>
    cases h
    have hx := excludes_zero_sound a x ha hg
    refine ⟨hx,?_⟩
    rcases (of_decide_eq_true hg) with hp | hn
    · exact positive_inv_sound a x ha hp
    · have hh : (a.hi:ℝ) < 0 := by exact_mod_cast hn
      unfold Encloses positiveInv
      push_cast
      exact ⟨one_div_le_one_div_of_neg_of_le hh ha.2,one_div_le_one_div_of_neg_of_le (ha.2.trans_lt hh) ha.1⟩
  next _ => contradiction

def absNonzero (a : Interval) : Option Interval :=
  if 0 < a.lo then some a else if a.hi < 0 then some (neg a) else none

theorem abs_nonzero_sound (a b : Interval) (x : ℝ) (ha : Encloses a x)
    (h : absNonzero a = some b) : 0 < b.lo ∧ x ≠ 0 ∧ Encloses b |x| := by
  unfold absNonzero at h
  split at h
  next hp =>
    cases h
    have hl : 0 < (a.lo:ℝ) := by exact_mod_cast hp
    have hx := hl.trans_le ha.1
    exact ⟨hp,hx.ne',by simpa [abs_of_pos hx] using ha⟩
  next _ =>
    split at h
    next hn =>
      cases h
      have hh : (a.hi:ℝ) < 0 := by exact_mod_cast hn
      have hx := ha.2.trans_lt hh
      exact ⟨by simp [neg,hn],hx.ne,by simpa [abs_of_neg hx] using neg_sound a x ha⟩
    next _ => contradiction

end AxiomADResearch.RationalLogBounds
