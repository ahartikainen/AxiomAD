import BinaryRangeReduction
import SoftplusRewrite
import SigmoidSharedExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.StableRangeCertificates
open BinaryRangeReduction

/-- The arithmetic on enclosure endpoints is exact rational arithmetic. -/
def shift (a : Bounds) (c : ℚ) : Bounds := ⟨a.lo+c,a.hi+c⟩
def neg (a : Bounds) : Bounds := ⟨-a.hi,-a.lo⟩
def add (a b : Bounds) : Bounds := ⟨a.lo+b.lo,a.hi+b.hi⟩
def mulNonneg (a b : Bounds) : Bounds := ⟨a.lo*b.lo,a.hi*b.hi⟩
def invPos (a : Bounds) : Bounds := ⟨1/a.hi,1/a.lo⟩

theorem shift_sound (a : Bounds) (c : ℚ) (x : ℝ) (h : a.encloses x) :
    (shift a c).encloses (x+(c : ℝ)) := by
  unfold shift Bounds.encloses
  push_cast
  exact ⟨add_le_add h.1 le_rfl,add_le_add h.2 le_rfl⟩

theorem neg_sound (a : Bounds) (x : ℝ) (h : a.encloses x) : (neg a).encloses (-x) := by
  unfold neg Bounds.encloses
  push_cast
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

theorem add_sound (a b : Bounds) (x y : ℝ) (ha : a.encloses x) (hb : b.encloses y) :
    (add a b).encloses (x+y) := by
  unfold add Bounds.encloses
  push_cast
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem mul_nonneg_sound (a b : Bounds) (x y : ℝ) (ha : a.encloses x) (hb : b.encloses y)
    (hla : 0 ≤ a.lo) (hlb : 0 ≤ b.lo) : (mulNonneg a b).encloses (x*y) := by
  have hla' : 0 ≤ (a.lo : ℝ) := by exact_mod_cast hla
  have hlb' : 0 ≤ (b.lo : ℝ) := by exact_mod_cast hlb
  unfold mulNonneg Bounds.encloses
  push_cast
  exact ⟨mul_le_mul ha.1 hb.1 hlb' (hla'.trans ha.1),
    mul_le_mul ha.2 hb.2 (hlb'.trans hb.1) (hla'.trans (ha.1.trans ha.2))⟩

theorem inv_pos_sound (a : Bounds) (x : ℝ) (ha : a.encloses x) (hl : 0 < a.lo) :
    (invPos a).encloses (1/x) := by
  have h : 0 < (a.lo : ℝ) := by exact_mod_cast hl
  unfold invPos Bounds.encloses
  push_cast
  exact ⟨one_div_le_one_div_of_le (h.trans_le ha.1) ha.2,one_div_le_one_div_of_le h ha.1⟩

/-- Enclose log of an enclosed positive argument, accounting for input
    uncertainty using monotonicity rather than rounding 1+x to binary64. -/
def logInterval (a : Bounds) (n : Nat) : Option Bounds := do
  let l ← logAuto a.lo n
  let h ← logAuto a.hi n
  pure ⟨l.lo,h.hi⟩

theorem log_interval_sound (a b : Bounds) (x : ℝ) (n : Nat) (ha : a.encloses x)
    (h : logInterval a n = some b) : b.encloses (Real.log x) := by
  unfold logInterval at h
  cases hl : logAuto a.lo n <;> simp [hl] at h
  next l =>
    cases hh : logAuto a.hi n <;> simp [hh] at h
    next u =>
      cases h
      obtain ⟨hp,hle⟩ := log_auto_sound _ _ _ hl
      obtain ⟨_,hue⟩ := log_auto_sound _ _ _ hh
      have hp' : 0 < (a.lo : ℝ) := by exact_mod_cast hp
      exact ⟨hle.1.trans (Real.log_le_log hp' ha.1),
        (Real.log_le_log (hp'.trans_le ha.1) ha.2).trans hue.2⟩

theorem log_interval_total (a : Bounds) (n : Nat) (h : 0 < a.lo) (hle : a.lo ≤ a.hi) :
    ∃ b, logInterval a n = some b := by
  obtain ⟨l,hl⟩ := log_auto_total a.lo n h
  obtain ⟨u,hu⟩ := log_auto_total a.hi n (h.trans_le hle)
  exact ⟨⟨l.lo,u.hi⟩,by simp [logInterval,hl,hu]⟩

def expm1Full (x : ℚ) (n : Nat) : Option Bounds := (expFull x n).map fun a => shift a (-1)

def log1pFull (x : ℚ) (n : Nat) : Option Bounds := logAuto (1+x) n

theorem expm1_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : expm1Full x n = some b) :
    b.encloses (Real.exp (x : ℝ)-1) := by
  unfold expm1Full at h
  cases he : expFull x n <;> simp only [he,Option.map_none,Option.map_some] at h
  next => contradiction
  next a =>
    cases h
    simpa only [Rat.cast_neg,Rat.cast_one,sub_eq_add_neg] using shift_sound a (-1) _ (exp_full_sound _ _ _ he)

theorem log1p_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : log1pFull x n = some b) :
    -1 < x ∧ b.encloses (Real.log (1+(x : ℝ))) := by
  obtain ⟨hp,he⟩ := log_auto_sound _ _ _ h
  exact ⟨by linarith only [hp],by simpa only [Rat.cast_add,Rat.cast_one] using he⟩

/-- All stable log-link functions share a nonpositive exp argument.
    Clamp its enclosure to its known exact range [0,1]. -/
def unitExp (x : ℚ) (n : Nat) : Option Bounds :=
  (expFull (-|x|) n).map fun a => ⟨max 0 a.lo,min 1 a.hi⟩

theorem unit_exp_sound (x : ℚ) (n : Nat) (b : Bounds) (h : unitExp x n = some b) :
    0 ≤ b.lo ∧ b.hi ≤ 1 ∧ b.lo ≤ b.hi ∧ b.encloses (Real.exp (-|(x : ℝ)|)) := by
  unfold unitExp at h
  cases he : expFull (-|x|) n <;> simp only [he,Option.map_none,Option.map_some] at h
  next => contradiction
  next a =>
    cases h
    have ha := exp_full_sound _ _ _ he
    simp only [Rat.cast_neg,Rat.cast_abs] at ha
    have hh : (⟨max 0 a.lo,min 1 a.hi⟩ : Bounds).encloses (Real.exp (-|(x : ℝ)|)) := by
      unfold Bounds.encloses
      push_cast
      exact ⟨max_le (Real.exp_pos _).le ha.1,le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))) ha.2⟩
    exact ⟨le_max_left _ _,min_le_left _ _,by exact_mod_cast hh.1.trans hh.2,hh⟩

theorem unit_exp_total (x : ℚ) (n : Nat) (hn : 0 < n) : ∃ b, unitExp x n = some b := by
  obtain ⟨a,ha⟩ := exp_full_total (-|x|) n (by linarith only [abs_nonneg x]) hn
  exact ⟨⟨max 0 a.lo,min 1 a.hi⟩,by simp [unitExp,ha]⟩

theorem softplus_identity (x : ℝ) :
    Real.log (1+Real.exp x) = max 0 x+Real.log (1+Real.exp (-|x|)) := by
  by_cases h : 0 ≤ x
  · rw [max_eq_right h,abs_of_nonneg h,softplus_rewrite]
  · have hn := lt_of_not_ge h
    rw [max_eq_left hn.le,abs_of_neg hn,neg_neg,zero_add]

def softplusFull (x : ℚ) (n : Nat) : Option Bounds := do
  let t ← unitExp x n
  let l ← logInterval (shift t 1) n
  pure (shift l (max 0 x))

theorem softplus_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : softplusFull x n = some b) :
    b.encloses (Real.log (1+Real.exp (x : ℝ))) := by
  unfold softplusFull at h
  cases ht : unitExp x n <;> simp [ht] at h
  next t =>
    cases hl : logInterval (shift t 1) n <;> simp [hl] at h
    next l =>
      cases h
      have he := (unit_exp_sound _ _ _ ht).2.2.2
      have hi := log_interval_sound _ _ _ n (shift_sound t 1 _ he) hl
      have hs := shift_sound l (max 0 x) _ hi
      push_cast at hs
      rw [softplus_identity,add_comm (max 0 (x : ℝ)),add_comm 1]
      exact hs

theorem softplus_full_total (x : ℚ) (n : Nat) (hn : 0 < n) : ∃ b, softplusFull x n = some b := by
  obtain ⟨t,ht⟩ := unit_exp_total x n hn
  obtain ⟨hl,_,hle,_⟩ := unit_exp_sound _ _ _ ht
  obtain ⟨l,hs⟩ := log_interval_total (shift t 1) n (by unfold shift; dsimp; linarith only [hl])
    (by unfold shift; dsimp; linarith only [hle])
  exact ⟨shift l (max 0 x),by simp [softplusFull,ht,hs]⟩

/-- The stable derivative and Hessian use t=exp(-abs(x)); no large exp
    and no subtraction of a rounded sigmoid close to one. -/
noncomputable def sigmoid (x : ℝ) : ℝ := Real.exp x/(1+Real.exp x)

theorem sigmoid_identity (x : ℝ) : sigmoid x =
    if 0 ≤ x then 1/(1+Real.exp (-|x|)) else Real.exp (-|x|)/(1+Real.exp (-|x|)) := by
  by_cases h : 0 ≤ x
  · simp only [h,abs_of_nonneg h,ite_true,sigmoid]
    exact (sigmoid_shared_exp x).symm
  · simp only [h,ite_false,abs_of_neg (lt_of_not_ge h),neg_neg,sigmoid]

theorem curvature_identity (x : ℝ) : sigmoid x*(1-sigmoid x) =
    Real.exp (-|x|)/(1+Real.exp (-|x|))^2 := by
  rw [sigmoid_identity]
  split <;> field_simp <;> ring

def sigmoidFull (x : ℚ) (n : Nat) : Option Bounds := do
  let t ← unitExp x n
  let v := invPos (shift t 1)
  pure (if 0 ≤ x then v else mulNonneg t v)

def curvatureFull (x : ℚ) (n : Nat) : Option Bounds := do
  let t ← unitExp x n
  let v := invPos (shift t 1)
  pure (mulNonneg t (mulNonneg v v))

theorem sigmoid_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : sigmoidFull x n = some b) :
    b.encloses (sigmoid (x : ℝ)) := by
  unfold sigmoidFull at h
  cases ht : unitExp x n <;> simp [ht] at h
  next t =>
    obtain ⟨hl,_,hle,he⟩ := unit_exp_sound _ _ _ ht
    have hpos : 0 < (shift t 1).lo := by unfold shift; dsimp; linarith only [hl]
    have hhi : 0 ≤ t.hi := hl.trans hle
    have hp : 0 ≤ (invPos (shift t 1)).lo := by unfold invPos shift; dsimp; positivity
    have hv := inv_pos_sound _ _ (shift_sound t 1 _ he) hpos
    simp only [Rat.cast_one,add_comm (Real.exp _) 1] at hv
    split at h
    next hx =>
      cases h
      rw [sigmoid_identity]
      have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
      simpa only [hx',ite_true] using hv
    next hx =>
      cases h
      rw [sigmoid_identity]
      have hx' : ¬ 0 ≤ (x : ℝ) := by exact_mod_cast hx
      simpa only [hx',ite_false,div_eq_mul_inv,one_mul] using mul_nonneg_sound _ _ _ _ he hv hl hp

theorem curvature_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : curvatureFull x n = some b) :
    b.encloses (sigmoid (x : ℝ)*(1-sigmoid (x : ℝ))) := by
  unfold curvatureFull at h
  cases ht : unitExp x n <;> simp [ht] at h
  next t =>
    cases h
    obtain ⟨hl,_,hle,he⟩ := unit_exp_sound _ _ _ ht
    have hpos : 0 < (shift t 1).lo := by unfold shift; dsimp; linarith only [hl]
    have hhi : 0 ≤ t.hi := hl.trans hle
    have hp : 0 ≤ (invPos (shift t 1)).lo := by unfold invPos shift; dsimp; positivity
    have hv := inv_pos_sound _ _ (shift_sound t 1 _ he) hpos
    simp only [Rat.cast_one,add_comm (Real.exp _) 1] at hv
    have hsq := mul_nonneg_sound _ _ _ _ hv hv hp hp
    have hpp : 0 ≤ (mulNonneg (invPos (shift t 1)) (invPos (shift t 1))).lo := mul_nonneg hp hp
    have ht' := mul_nonneg_sound _ _ _ _ he hsq hl hpp
    rw [curvature_identity]
    simpa only [div_eq_mul_inv,one_mul,pow_two,mul_inv_rev] using ht'

/-- Both signs of log sigmoid reduce to the stable softplus, including the
    tail where computing log of the rounded sigmoid would lose information. -/
def logSigmoidFull (x : ℚ) (n : Nat) : Option Bounds := (softplusFull (-x) n).map neg

def log1mSigmoidFull (x : ℚ) (n : Nat) : Option Bounds := (softplusFull x n).map neg

theorem log_sigmoid_identity (x : ℝ) : Real.log (sigmoid x) = -Real.log (1+Real.exp (-x)) := by
  have h : sigmoid x = 1/(1+Real.exp (-x)) := (sigmoid_shared_exp x).symm
  rw [h,Real.log_div one_ne_zero (by positivity),Real.log_one,zero_sub]

theorem log1m_sigmoid_identity (x : ℝ) : Real.log (1-sigmoid x) = -Real.log (1+Real.exp x) := by
  have h : 1-sigmoid x = 1/(1+Real.exp x) := by unfold sigmoid; field_simp; ring
  rw [h,Real.log_div one_ne_zero (by positivity),Real.log_one,zero_sub]

theorem log_sigmoid_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : logSigmoidFull x n = some b) :
    b.encloses (Real.log (sigmoid (x : ℝ))) := by
  unfold logSigmoidFull at h
  cases hs : softplusFull (-x) n <;> simp only [hs,Option.map_none,Option.map_some] at h
  next => contradiction
  next a =>
    cases h
    rw [log_sigmoid_identity]
    simpa only [Rat.cast_neg] using neg_sound a _ (softplus_full_sound _ _ _ hs)

theorem log1m_sigmoid_full_sound (x : ℚ) (n : Nat) (b : Bounds) (h : log1mSigmoidFull x n = some b) :
    b.encloses (Real.log (1-sigmoid (x : ℝ))) := by
  unfold log1mSigmoidFull at h
  cases hs : softplusFull x n <;> simp only [hs,Option.map_none,Option.map_some] at h
  next => contradiction
  next a =>
    cases h
    rw [log1m_sigmoid_identity]
    exact neg_sound a _ (softplus_full_sound _ _ _ hs)

end AxiomADResearch.StableRangeCertificates
