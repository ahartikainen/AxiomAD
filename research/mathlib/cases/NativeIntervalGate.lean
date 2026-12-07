import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.NativeIntervalGate

/-- Error radius for a reported value relative to both enclosure endpoints,
matching the independent Python gate. -/
noncomputable def radius (lo hi reported : ℝ) : ℝ := max |reported-lo| |reported-hi|

theorem radius_sound (lo hi exact reported : ℝ) (hl : lo ≤ exact) (hu : exact ≤ hi) :
    |reported-exact| ≤ radius lo hi reported := by
  have ha := le_max_left |reported-lo| |reported-hi|
  have hb := le_max_right |reported-lo| |reported-hi|
  have hc := le_abs_self (reported-lo)
  have hd := neg_le_abs (reported-hi)
  apply abs_le.mpr
  constructor <;> unfold radius at * <;> linarith

theorem gate_sound (lo hi exact reported tolerance : ℝ) (hl : lo ≤ exact) (hu : exact ≤ hi)
    (accept : radius lo hi reported ≤ tolerance) : |reported-exact| ≤ tolerance :=
  (radius_sound lo hi exact reported hl hu).trans accept

/-- All six reported vectors can share a single absolute tolerance; shape
agreement and enclosure containment are required before applying this theorem. -/
theorem vector_gate {ι : Type} (lo hi exact reported : ι → ℝ) (tolerance : ℝ)
    (contains : ∀ i, lo i ≤ exact i ∧ exact i ≤ hi i)
    (accept : ∀ i, radius (lo i) (hi i) (reported i) ≤ tolerance) :
    ∀ i, |reported i-exact i| ≤ tolerance :=
  fun i => gate_sound _ _ _ _ _ (contains i).1 (contains i).2 (accept i)

/-- The endpoint radius is optimal among all uniform absolute error bounds
for the enclosure, provided that the enclosure is nonempty. -/
theorem radius_le_iff (lo hi reported tolerance : ℝ) (h : lo ≤ hi) :
    radius lo hi reported ≤ tolerance ↔
      ∀ x : ℝ, lo ≤ x → x ≤ hi → |reported-x| ≤ tolerance := by
  constructor
  · intro ht x hl hu
    exact gate_sound _ _ _ _ _ hl hu ht
  · intro ht
    exact max_le (ht lo le_rfl h) (ht hi h le_rfl)

/-- An affine inequality on a closed interval is certified at its endpoints. -/
theorem linear_le_between (lo hi x a b : ℝ) (hl : lo ≤ x) (hu : x ≤ hi)
    (hlo : a*lo ≤ b) (hhi : a*hi ≤ b) : a*x ≤ b := by
  by_cases ha : 0 ≤ a
  · exact (mul_le_mul_of_nonneg_left hu ha).trans hhi
  · exact (mul_le_mul_of_nonpos_left hl (le_of_not_ge ha)).trans hlo

/-- A relative tolerance is measured against the ideal result, not the
reported approximation. -/
def relativeError (x reported atol rtol : ℝ) : Prop :=
  |reported-x| ≤ atol+rtol*|x|

theorem relative_nonneg_between (lo hi x reported atol rtol : ℝ)
    (hp : 0 ≤ lo) (hl : lo ≤ x) (hu : x ≤ hi)
    (hlo : relativeError lo reported atol rtol)
    (hhi : relativeError hi reported atol rtol) : relativeError x reported atol rtol := by
  unfold relativeError at *
  rw [abs_of_nonneg hp,abs_le] at hlo
  rw [abs_of_nonneg (hp.trans (hl.trans hu)),abs_le] at hhi
  rw [abs_of_nonneg (hp.trans hl),abs_le]
  have h1 := linear_le_between lo hi x (1-rtol) (atol+reported) hl hu
    (by linarith only [hlo.1]) (by linarith only [hhi.1])
  have h2 := linear_le_between lo hi x (-1-rtol) (atol-reported) hl hu
    (by linarith only [hlo.2]) (by linarith only [hhi.2])
  constructor <;> linarith only [h1,h2]

theorem relative_nonpos_between (lo hi x reported atol rtol : ℝ)
    (hp : hi ≤ 0) (hl : lo ≤ x) (hu : x ≤ hi)
    (hlo : relativeError lo reported atol rtol)
    (hhi : relativeError hi reported atol rtol) : relativeError x reported atol rtol := by
  unfold relativeError at *
  rw [abs_of_nonpos (hl.trans (hu.trans hp)),abs_le] at hlo
  rw [abs_of_nonpos hp,abs_le] at hhi
  rw [abs_of_nonpos (hu.trans hp),abs_le]
  have h1 := linear_le_between lo hi x (1+rtol) (atol+reported) hl hu
    (by linarith only [hlo.1]) (by linarith only [hhi.1])
  have h2 := linear_le_between lo hi x (-1+rtol) (atol-reported) hl hu
    (by linarith only [hlo.2]) (by linarith only [hhi.2])
  constructor <;> linarith only [h1,h2]

/-- Endpoints and the zero crossing are necessary and sufficient for an
absolute-plus-relative error bound over every point of a nonempty interval. -/
theorem relative_interval_iff (lo hi reported atol rtol : ℝ) (h : lo ≤ hi) :
    (relativeError lo reported atol rtol ∧ relativeError hi reported atol rtol ∧
      (lo ≤ 0 → 0 ≤ hi → relativeError 0 reported atol rtol)) ↔
    ∀ x : ℝ, lo ≤ x → x ≤ hi → relativeError x reported atol rtol := by
  constructor
  · rintro ⟨hl,hu,hz⟩ x hx hx'
    by_cases hn : hi ≤ 0
    · exact relative_nonpos_between _ _ _ _ _ _ hn hx hx' hl hu
    by_cases hp : 0 ≤ lo
    · exact relative_nonneg_between _ _ _ _ _ _ hp hx hx' hl hu
    have hl0 := (le_of_not_ge hp)
    have hh0 := (le_of_not_ge hn)
    by_cases hx0 : x ≤ 0
    · exact relative_nonpos_between _ _ _ _ _ _ le_rfl hx hx0 hl (hz hl0 hh0)
    · exact relative_nonneg_between _ _ _ _ _ _ le_rfl (le_of_not_ge hx0) hx' (hz hl0 hh0) hu
  · intro hall
    exact ⟨hall lo le_rfl h,hall hi h le_rfl,fun hl hu => hall 0 hl hu⟩

/-- Executable rational acceptance gate. Inverted enclosures and negative
error budgets are rejected, even when the universal spec would be vacuous. -/
def relativeGate (lo hi reported atol rtol : ℚ) : Bool :=
  decide (lo ≤ hi ∧ 0 ≤ atol ∧ 0 ≤ rtol ∧
    |reported-lo| ≤ atol+rtol*|lo| ∧ |reported-hi| ≤ atol+rtol*|hi| ∧
    (lo ≤ 0 → 0 ≤ hi → |reported| ≤ atol))

/-- The gate accepts exactly when every enclosed real result satisfies the
requested error bound (and the input interval and tolerances are valid). -/
theorem relative_gate_iff (lo hi reported atol rtol : ℚ) :
    relativeGate lo hi reported atol rtol = true ↔
    lo ≤ hi ∧ 0 ≤ atol ∧ 0 ≤ rtol ∧
      ∀ x : ℝ, (lo:ℝ) ≤ x → x ≤ (hi:ℝ) → relativeError x reported atol rtol := by
  unfold relativeGate
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hl,ha,hr,hlo,hhi,hz⟩
    refine ⟨hl,ha,hr,(relative_interval_iff lo hi reported atol rtol (by exact_mod_cast hl)).mp ?_⟩
    refine ⟨?_,?_,?_⟩
    · unfold relativeError
      exact_mod_cast hlo
    · unfold relativeError
      exact_mod_cast hhi
    · intro hlo0 hhi0
      unfold relativeError
      simp only [sub_zero,abs_zero,mul_zero,add_zero]
      exact_mod_cast hz (by exact_mod_cast hlo0) (by exact_mod_cast hhi0)
  · rintro ⟨hl,ha,hr,hall⟩
    obtain ⟨hlo,hhi,hz⟩ := (relative_interval_iff lo hi reported atol rtol
      (by exact_mod_cast hl)).mpr hall
    refine ⟨hl,ha,hr,?_,?_,?_⟩
    · unfold relativeError at hlo
      exact_mod_cast hlo
    · unfold relativeError at hhi
      exact_mod_cast hhi
    · intro hlo0 hhi0
      have hh := hz (by exact_mod_cast hlo0) (by exact_mod_cast hhi0)
      simp only [relativeError,sub_zero,abs_zero,mul_zero,add_zero] at hh
      exact_mod_cast hh

/-- With a sound enclosure, successful admission certifies the actual value. -/
theorem relative_gate_sound (lo hi reported atol rtol : ℚ) (x : ℝ)
    (hl : (lo:ℝ) ≤ x) (hu : x ≤ (hi:ℝ))
    (h : relativeGate lo hi reported atol rtol = true) : relativeError x reported atol rtol :=
  ((relative_gate_iff _ _ _ _ _).mp h).2.2.2 x hl hu

-- Regression: the former independent numerator/denominator bound rejects
-- this valid interval, while the sharp gate accepts every point in it.
example : relativeGate 1 2 1 0 (1/2) = true := by norm_num [relativeGate]
-- Crossing zero requires the absolute error condition at zero itself.
example : relativeGate (-1) 1 1 0 2 = false := by norm_num [relativeGate]
example : relativeGate 2 1 1 10 0 = false := by norm_num [relativeGate]
example : relativeGate 1 1 1 (-1) 1 = false := by norm_num [relativeGate]

end AxiomADResearch.NativeIntervalGate
