import StableRangeCertificates
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.StableReductionCertificates
open BinaryRangeReduction StableRangeCertificates

/-- All lanes (including duplicates) are retained. Empty sum is exactly 0. -/
def shiftedSum (xs : List ℚ) (m : ℚ) (n : Nat) : Option Bounds :=
  match xs with
  | [] => some ⟨0,0⟩
  | x :: rest => do
    let a ← unitExp (x-m) n
    let b ← shiftedSum rest m n
    pure (add a b)

noncomputable def shiftedExact (xs : List ℚ) (m : ℚ) : ℝ :=
  (xs.map fun x => Real.exp ((x : ℝ)-(m : ℝ))).sum

theorem shifted_sum_sound (xs : List ℚ) (m : ℚ) (n : Nat) (b : Bounds)
    (hm : ∀ x ∈ xs, x ≤ m) (h : shiftedSum xs m n = some b) :
    b.encloses (shiftedExact xs m) := by
  induction xs generalizing b with
  | nil =>
    simp [shiftedSum] at h
    subst b
    simp [shiftedExact,Bounds.encloses]
  | cons x rest ih =>
    simp only [shiftedSum] at h
    cases ha : unitExp (x-m) n <;> simp [ha] at h
    next a =>
      cases hb : shiftedSum rest m n <;> simp [hb] at h
      next tail =>
        subst b
        have hx := hm x (by simp)
        have hx' : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hx
        have he := (unit_exp_sound _ _ _ ha).2.2.2
        simp only [Rat.cast_sub,abs_of_nonpos (sub_nonpos.mpr hx'),neg_neg] at he
        have ht := ih tail (fun y hy => hm y (by simp [hy])) hb
        change (add a tail).encloses (Real.exp ((x : ℝ)-(m : ℝ))+shiftedExact rest m)
        exact add_sound a tail _ _ he ht

theorem shifted_sum_total (xs : List ℚ) (m : ℚ) (n : Nat) (hn : 0 < n) :
    ∃ b, shiftedSum xs m n = some b := by
  induction xs with
  | nil => exact ⟨⟨0,0⟩,rfl⟩
  | cons x rest ih =>
    obtain ⟨a,ha⟩ := unit_exp_total (x-m) n hn
    obtain ⟨b,hb⟩ := ih
    exact ⟨add a b,by simp [shiftedSum,ha,hb]⟩

theorem shifted_exact_nonneg (xs : List ℚ) (m : ℚ) : 0 ≤ shiftedExact xs m := by
  unfold shiftedExact
  apply List.sum_nonneg
  intro a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  exact (Real.exp_pos _).le

/-- A maximum actually attained by an input yields a summand exp(0)=1.
    This supplies a proven denominator floor even with coarse approximations. -/
theorem shifted_exact_lower (xs : List ℚ) (m : ℚ) (hm : m ∈ xs) :
    1 ≤ shiftedExact xs m := by
  induction xs with
  | nil => simp at hm
  | cons x rest ih =>
    simp only [List.mem_cons] at hm
    change 1 ≤ Real.exp ((x : ℝ)-(m : ℝ))+shiftedExact rest m
    rcases hm with he | ht
    · subst x
      rw [sub_self,Real.exp_zero]
      linarith only [shifted_exact_nonneg rest m]
    · linarith only [ih ht,Real.exp_pos ((x : ℝ)-(m : ℝ))]

def shiftedDenominator (xs : List ℚ) (m : ℚ) (n : Nat) : Option Bounds :=
  (shiftedSum xs m n).map fun a => ⟨max 1 a.lo,a.hi⟩

theorem denominator_sound (xs : List ℚ) (m : ℚ) (n : Nat) (b : Bounds)
    (hm : m ∈ xs ∧ ∀ x ∈ xs, x ≤ m) (h : shiftedDenominator xs m n = some b) :
    1 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.encloses (shiftedExact xs m) := by
  unfold shiftedDenominator at h
  cases hs : shiftedSum xs m n <;> simp only [hs,Option.map_none,Option.map_some] at h
  next => contradiction
  next a =>
    cases h
    have he := shifted_sum_sound xs m n a hm.2 hs
    have hi : (⟨max 1 a.lo,a.hi⟩ : Bounds).encloses (shiftedExact xs m) := by
      unfold Bounds.encloses
      push_cast
      exact ⟨max_le (shifted_exact_lower xs m hm.1) he.1,he.2⟩
    exact ⟨le_max_left _ _,by exact_mod_cast hi.1.trans hi.2,hi⟩

theorem denominator_total (xs : List ℚ) (m : ℚ) (n : Nat) (hn : 0 < n) :
    ∃ b, shiftedDenominator xs m n = some b := by
  obtain ⟨a,ha⟩ := shifted_sum_total xs m n hn
  exact ⟨⟨max 1 a.lo,a.hi⟩,by simp [shiftedDenominator,ha]⟩

noncomputable def expSum (xs : List ℚ) : ℝ := (xs.map fun x => Real.exp (x : ℝ)).sum

theorem shift_identity (xs : List ℚ) (m : ℚ) : expSum xs = Real.exp (m : ℝ)*shiftedExact xs m := by
  unfold expSum shiftedExact
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [← Real.exp_add]
  congr 1
  ring

theorem logsumexp_identity (xs : List ℚ) (m : ℚ) (hm : m ∈ xs) :
    Real.log (expSum xs) = (m : ℝ)+Real.log (shiftedExact xs m) := by
  have hp : 0 < shiftedExact xs m := lt_of_lt_of_le zero_lt_one (shifted_exact_lower xs m hm)
  rw [shift_identity xs m,Real.log_mul (Real.exp_ne_zero _) hp.ne',Real.log_exp]

/-- Maximum selection is executable. Empty input is rejected rather than
    interpreting Mathlib's totalized log(0) as a valid statistical value. -/
def logsumexpFull (xs : List ℚ) (n : Nat) : Option Bounds := do
  let m ← xs.max?
  let d ← shiftedDenominator xs m n
  let l ← logInterval d n
  pure (shift l m)

theorem logsumexp_full_sound (xs : List ℚ) (n : Nat) (b : Bounds)
    (h : logsumexpFull xs n = some b) : xs ≠ [] ∧ b.encloses (Real.log (expSum xs)) := by
  unfold logsumexpFull at h
  cases hm : xs.max? <;> simp [hm] at h
  next m =>
    have hmax := List.max?_eq_some_iff.mp hm
    cases hd : shiftedDenominator xs m n <;> simp [hd] at h
    next d =>
      cases hl : logInterval d n <;> simp [hl] at h
      next l =>
        subst b
        have hde := (denominator_sound xs m n d hmax hd).2.2
        have hle := log_interval_sound _ _ _ n hde hl
        have he := shift_sound l m _ hle
        rw [logsumexp_identity xs m hmax.1,add_comm]
        exact ⟨fun hn => by simp [hn] at hm,he⟩

theorem logsumexp_full_total (xs : List ℚ) (n : Nat) (hn : 0 < n) (hne : xs ≠ []) :
    ∃ b, logsumexpFull xs n = some b := by
  cases hm : xs.max? with
  | none => exact False.elim (hne (List.max?_eq_none_iff.mp hm))
  | some m =>
    have hmax := List.max?_eq_some_iff.mp hm
    obtain ⟨d,hd⟩ := denominator_total xs m n hn
    obtain ⟨hp,hle,_⟩ := denominator_sound xs m n d hmax hd
    obtain ⟨l,hl⟩ := log_interval_total d n (lt_of_lt_of_le zero_lt_one hp) hle
    exact ⟨shift l m,by simp [logsumexpFull,hm,hd,hl]⟩

/-- Certify any selected softmax component using the same denominator.
    Membership is checked; the reduction includes repeated entries. -/
def softmaxFull (xs : List ℚ) (x : ℚ) (n : Nat) : Option Bounds := do
  let m ← xs.max?
  if x ∈ xs then
    let d ← shiftedDenominator xs m n
    let a ← unitExp (x-m) n
    pure (mulNonneg a (invPos d))
  else none

theorem softmax_full_sound (xs : List ℚ) (x : ℚ) (n : Nat) (b : Bounds)
    (h : softmaxFull xs x n = some b) :
    x ∈ xs ∧ b.encloses (Real.exp (x : ℝ)/expSum xs) := by
  unfold softmaxFull at h
  cases hm : xs.max? <;> simp [hm] at h
  next m =>
    by_cases hx : x ∈ xs
    · simp [hx] at h
      have hmax := List.max?_eq_some_iff.mp hm
      cases hd : shiftedDenominator xs m n <;> simp [hd] at h
      next d =>
        cases ha : unitExp (x-m) n <;> simp [ha] at h
        next a =>
          subst b
          obtain ⟨hl,_,he⟩ := denominator_sound xs m n d hmax hd
          obtain ⟨hal,_,_,hae⟩ := unit_exp_sound _ _ _ ha
          have hx' : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmax.2 x hx
          simp only [Rat.cast_sub,abs_of_nonpos (sub_nonpos.mpr hx'),neg_neg] at hae
          have hp : 0 < d.lo := zero_lt_one.trans_le hl
          have hhi : 0 < d.hi := by
            have hh := he.1.trans he.2
            exact hp.trans_le (by exact_mod_cast hh)
          have hv : 0 ≤ (invPos d).lo := by unfold invPos; positivity
          have he' := mul_nonneg_sound a (invPos d) _ _ hae (inv_pos_sound d _ he hp) hal hv
          have hid : Real.exp (x : ℝ)/expSum xs = Real.exp ((x : ℝ)-(m : ℝ))*(1/shiftedExact xs m) := by
            rw [shift_identity xs m,Real.exp_sub]
            ring_nf
          exact ⟨hx,hid ▸ he'⟩
    · simp [hx] at h

end AxiomADResearch.StableReductionCertificates
