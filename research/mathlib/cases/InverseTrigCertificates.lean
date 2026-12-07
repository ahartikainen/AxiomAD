import TrigRangeCertificates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace AxiomADResearch.InverseTrigCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates TrigRangeCertificates

/-- Small-argument arctan with uniform geometric convergence. -/
def atanSmall (x : ℚ) (n : ℕ) : Option Bounds :=
  if |x| ≤ 1/2 then some (Bounds.around (atanApprox x n) (oddRadius x n)) else none

theorem atan_small_sound (x : ℚ) (n : ℕ) (b : Bounds) (h : atanSmall x n = some b) :
    b.encloses (Real.arctan (x : ℝ)) := by
  unfold atanSmall at h
  split at h
  next hx =>
    simp only [Option.some.injEq] at h
    subst b
    exact BinaryRangeReduction.around_sound _ _ _ (atan_error x n (by linarith))
  next _ => contradiction

/-- Reduce around zero, one, or by reciprocal. -/
def atanPos (x : ℚ) (n p : ℕ) : Option Bounds :=
  if x ≤ 1/2 then atanSmall x n
  else if x ≤ 2 then do
    let b ← atanSmall ((x-1)/(x+1)) n
    pure (add (scale (piBounds p) (1/4)) b)
  else do
    let b ← atanSmall (1/x) n
    pure (add (scale (piBounds p) (1/2)) (neg b))

theorem atan_pos_sound (x : ℚ) (n p : ℕ) (b : Bounds) (h : atanPos x n p = some b) :
    b.encloses (Real.arctan (x : ℝ)) := by
  unfold atanPos at h
  split at h
  · exact atan_small_sound _ _ _ h
  next hx =>
    have hp2 : (1:ℝ) < 2*(x:ℝ) := by exact_mod_cast (show (1:ℚ) < 2*x by linarith)
    have hp : (1/2:ℝ) < (x:ℝ) := by linarith
    split at h
    next _ =>
      cases hs : atanSmall ((x-1)/(x+1)) n <;> simp [hs] at h
      next a =>
        subst b
        have ha := atan_small_sound _ _ _ hs
        push_cast at ha
        have he := add_sound _ _ _ _ (scale_sound _ (1/4) _ (pi_bounds_sound p)) ha
        push_cast at he
        have hr : ((x:ℝ)-1)/((x:ℝ)+1) < 1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
        have ht := Real.arctan_add (x := 1) (y := ((x:ℝ)-1)/((x:ℝ)+1)) (by simpa using hr)
        rw [Real.arctan_one] at ht
        have hratio : (1+((x:ℝ)-1)/((x:ℝ)+1))/(1-1*(((x:ℝ)-1)/((x:ℝ)+1))) = (x:ℝ) := by
          apply (div_eq_iff (show 1-1*(((x:ℝ)-1)/((x:ℝ)+1)) ≠ 0 by linarith)).2
          field_simp [show (x:ℝ)+1 ≠ 0 by linarith]
          ring
        rw [hratio] at ht
        rw [← ht]
        convert he using 2 <;> ring
    next _ =>
      cases hs : atanSmall (1/x) n <;> rw [hs] at h <;> simp at h
      next a =>
        subst b
        have ha := atan_small_sound _ _ _ hs
        push_cast at ha
        rw [one_div,Real.arctan_inv_of_pos (by linarith : 0 < (x:ℝ))] at ha
        have he := add_sound _ _ _ _ (scale_sound _ (1/2) _ (pi_bounds_sound p)) (neg_sound _ _ ha)
        push_cast at he
        convert he using 2 <;> ring

def atanFull (x : ℚ) (n p : ℕ) : Option Bounds :=
  if 0 ≤ x then atanPos x n p else (atanPos (-x) n p).map neg

theorem atan_full_sound (x : ℚ) (n p : ℕ) (b : Bounds) (h : atanFull x n p = some b) :
    b.encloses (Real.arctan (x : ℝ)) := by
  unfold atanFull at h
  split at h
  · exact atan_pos_sound _ _ _ _ h
  · cases hs : atanPos (-x) n p <;> simp [hs] at h
    next a =>
      subst b
      have he := neg_sound _ _ (atan_pos_sound _ _ _ _ hs)
      simpa only [Rat.cast_neg,Real.arctan_neg,neg_neg] using he

theorem atan_pos_total (x : ℚ) (n p : ℕ) (hx : 0 ≤ x) : ∃ b, atanPos x n p = some b := by
  unfold atanPos
  split
  next h =>
    have hs : |x| ≤ 1/2 := by rwa [abs_of_nonneg hx]
    simp only [atanSmall,hs,ite_true]
    exact ⟨_,rfl⟩
  next h =>
    split
    next hu =>
      have hp : 0 < x+1 := by linarith
      have hsmall : |(x-1)/(x+1)| ≤ 1/2 := by
        rw [abs_le,le_div_iff₀ hp,div_le_iff₀ hp]
        constructor <;> linarith
      simp only [atanSmall,hsmall,ite_true]
      exact ⟨_,rfl⟩
    next hu =>
      have hp : 0 < x := by linarith
      have hsmall : |1/x| ≤ 1/2 := by
        rw [abs_of_nonneg (by positivity),div_le_iff₀ hp]
        linarith
      simp only [atanSmall,hsmall,ite_true]
      exact ⟨_,rfl⟩

theorem atan_full_total (x : ℚ) (n p : ℕ) : ∃ b, atanFull x n p = some b := by
  unfold atanFull
  split
  next h => exact atan_pos_total _ _ _ h
  next h =>
    obtain ⟨b,hb⟩ := atan_pos_total (-x) n p (by linarith)
    exact ⟨neg b,by simp [hb]⟩

/-- Monotonicity transfers rational input intervals through arctangent. -/
def atanInterval (a : Bounds) (n p : ℕ) : Option Bounds := do
  let l ← atanFull a.lo n p
  let u ← atanFull a.hi n p
  pure ⟨l.lo,u.hi⟩

theorem atan_interval_sound (a b : Bounds) (x : ℝ) (n p : ℕ) (ha : a.encloses x)
    (h : atanInterval a n p = some b) : b.encloses (Real.arctan x) := by
  unfold atanInterval at h
  cases hl : atanFull a.lo n p <;> simp [hl] at h
  next l =>
    cases hu : atanFull a.hi n p <;> simp [hu] at h
    next u =>
      subst b
      exact ⟨(atan_full_sound _ _ _ _ hl).1.trans (Real.arctan_le_arctan_iff.mpr ha.1),
        (Real.arctan_le_arctan_iff.mpr ha.2).trans (atan_full_sound _ _ _ _ hu).2⟩

/-- A proposed rational square-root bracket is checked, not trusted. -/
def asinFull (x lo hi : ℚ) (n p : ℕ) : Option Bounds :=
  if x = 1 then some (scale (piBounds p) (1/2))
  else if x = -1 then some (scale (piBounds p) (-1/2))
  else if -1 < x ∧ x < 1 ∧ sqrtBracket (1-x^2) lo hi = true then do
    let a ← quotient ⟨x,x⟩ ⟨lo,hi⟩
    atanInterval a n p
  else none

theorem asin_full_sound (x lo hi : ℚ) (n p : ℕ) (b : Bounds) (h : asinFull x lo hi n p = some b) :
    -1 ≤ x ∧ x ≤ 1 ∧ b.encloses (Real.arcsin (x:ℝ)) := by
  unfold asinFull at h
  split at h
  next hx =>
    subst x
    simp only [Option.some.injEq] at h
    subst b
    refine ⟨by norm_num,le_rfl,?_⟩
    rw [Rat.cast_one,Real.arcsin_one]
    have he := scale_sound _ (1/2) _ (pi_bounds_sound p)
    push_cast at he
    convert he using 1
    ring
  next _ =>
    split at h
    next hx =>
      subst x
      simp only [Option.some.injEq] at h
      subst b
      refine ⟨le_rfl,by norm_num,?_⟩
      rw [Rat.cast_neg,Rat.cast_one,Real.arcsin_neg_one]
      have he := scale_sound _ (-1/2) _ (pi_bounds_sound p)
      push_cast at he
      convert he using 1
      ring
    next _ =>
      split at h
      next hx =>
        cases ha : quotient (⟨x,x⟩ : Bounds) ⟨lo,hi⟩ <;> simp [ha] at h
        next a =>
          have hs := (sqrt_bracket_sound _ _ _ hx.2.2).2
          push_cast at hs
          obtain ⟨_,he⟩ := quotient_sound _ _ _ (x:ℝ) _ ⟨le_rfl,le_rfl⟩ hs ha
          have hv := atan_interval_sound _ _ _ n p he h
          refine ⟨hx.1.le,hx.2.1.le,?_⟩
          rw [Real.arcsin_eq_arctan (show (x:ℝ) ∈ Set.Ioo (-1) 1 from ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2.1⟩)]
          exact hv
      next _ => contradiction

def acosFull (x lo hi : ℚ) (n p : ℕ) : Option Bounds := do
  let a ← asinFull x lo hi n p
  pure (add (scale (piBounds p) (1/2)) (neg a))

theorem acos_full_sound (x lo hi : ℚ) (n p : ℕ) (b : Bounds) (h : acosFull x lo hi n p = some b) :
    -1 ≤ x ∧ x ≤ 1 ∧ b.encloses (Real.arccos (x:ℝ)) := by
  unfold acosFull at h
  cases ha : asinFull x lo hi n p <;> simp [ha] at h
  next a =>
    subst b
    obtain ⟨hl,hu,he⟩ := asin_full_sound _ _ _ _ _ _ ha
    refine ⟨hl,hu,?_⟩
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    convert add_sound _ _ _ _ (scale_sound _ (1/2) _ (pi_bounds_sound p)) (neg_sound _ _ he) using 2 <;> push_cast <;> ring

end AxiomADResearch.InverseTrigCertificates
