import InverseTrigCertificates
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace AxiomADResearch.BranchDomainCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open TrigRangeCertificates InverseTrigCertificates
open Real Set

/-- Principal angle (-pi,pi]. Signed zero is not represented by rationals;
    native IEEE signed-zero semantics require a separate bit-level gate. -/
noncomputable def atan2Real (y x : ℝ) : ℝ := Complex.arg ⟨x,y⟩

theorem arg_pos_re (z : ℂ) (hx : 0 < z.re) : Complex.arg z = Real.arctan (z.im/z.re) := by
  have hn := (Complex.neg_pi_div_two_lt_arg_iff (z := z)).2 (Or.inl hx)
  have hp := (Complex.arg_lt_pi_div_two_iff (z := z)).2 (Or.inl hx)
  rw [← Complex.tan_arg, Real.arctan_tan hn hp]

theorem atan2_branches (y x : ℝ) : atan2Real y x =
    if 0 < x then Real.arctan (y/x)
    else if x < 0 then
      if 0 ≤ y then Real.arctan (y/x)+Real.pi else Real.arctan (y/x)-Real.pi
    else if 0 < y then Real.pi/2 else if y < 0 then -(Real.pi/2) else 0 := by
  let z : ℂ := ⟨x,y⟩
  change Complex.arg z = _
  split_ifs with hx hn hy hpos hneg
  · exact arg_pos_re z hx
  · have hr := arg_pos_re (-z) (by change 0 < -x; linarith)
    have he := (Complex.arg_neg_eq_arg_sub_pi_iff (x := z)).2 (show 0 < y ∨ y = 0 ∧ x < 0 by
      rcases lt_or_eq_of_le hy with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm,hn⟩)
    change Complex.arg (-z) = Complex.arg z-Real.pi at he
    change Complex.arg (-z) = Real.arctan ((-y)/(-x)) at hr
    rw [neg_div_neg_eq] at hr
    linarith
  · have hr := arg_pos_re (-z) (by change 0 < -x; linarith)
    have he := Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := z) (by change y < 0; linarith)
    change Complex.arg (-z) = Real.arctan ((-y)/(-x)) at hr
    rw [neg_div_neg_eq] at hr
    linarith
  · exact Complex.arg_eq_pi_div_two_iff.mpr ⟨by change x = 0; linarith,hpos⟩
  · exact Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨by change x = 0; linarith,hneg⟩
  · exact Complex.arg_eq_zero_iff.mpr ⟨by change 0 ≤ x; linarith,by change y = 0; linarith⟩

def atan2Full (y x : ℚ) (n p : ℕ) : Option Bounds :=
  if 0 < x then atanFull (y/x) n p
  else if x < 0 then do
    let b ← atanFull (y/x) n p
    pure (add b (if 0 ≤ y then piBounds p else neg (piBounds p)))
  else if 0 < y then some (scale (piBounds p) (1/2))
  else if y < 0 then some (scale (piBounds p) (-1/2)) else none

theorem atan2_full_sound (y x : ℚ) (n p : ℕ) (b : Bounds) (h : atan2Full y x n p = some b) :
    (x ≠ 0 ∨ y ≠ 0) ∧ b.encloses (atan2Real y x) := by
  rw [atan2_branches]
  unfold atan2Full at h
  split at h
  next hx =>
    have hr : 0 < (x:ℝ) := by exact_mod_cast hx
    rw [ite_eq_left hr]
    exact ⟨Or.inl hx.ne',by simpa only [Rat.cast_div] using atan_full_sound _ _ _ _ h⟩
  next hx =>
    have hr : ¬ 0 < (x:ℝ) := by exact_mod_cast hx
    rw [ite_eq_right hr]
    split at h
    next hn =>
      have hn' : (x:ℝ) < 0 := by exact_mod_cast hn
      rw [ite_eq_left hn']
      cases ha : atanFull (y/x) n p <;> simp [ha] at h
      next a =>
        subst b
        have he := atan_full_sound _ _ _ _ ha
        push_cast at he
        refine ⟨Or.inl hn.ne,?_⟩
        by_cases hy : 0 ≤ y
        · have hy' : 0 ≤ (y:ℝ) := by exact_mod_cast hy
          rw [ite_eq_left hy,ite_eq_left hy']
          exact add_sound _ _ _ _ he (pi_bounds_sound p)
        · have hy' : ¬ 0 ≤ (y:ℝ) := by exact_mod_cast hy
          rw [ite_eq_right hy,ite_eq_right hy',sub_eq_add_neg]
          exact add_sound _ _ _ _ he (neg_sound _ _ (pi_bounds_sound p))
    next hn =>
      have hn' : ¬ (x:ℝ) < 0 := by exact_mod_cast hn
      rw [ite_eq_right hn']
      split at h
      next hy =>
        have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
        rw [ite_eq_left hy']
        simp only [Option.some.injEq] at h
        subst b
        refine ⟨Or.inr hy.ne',?_⟩
        have he := scale_sound _ (1/2) _ (pi_bounds_sound p)
        push_cast at he
        convert he using 1
        ring
      next hy =>
        have hy' : ¬ 0 < (y:ℝ) := by exact_mod_cast hy
        rw [ite_eq_right hy']
        split at h
        next hy2 =>
          have hy2' : (y:ℝ) < 0 := by exact_mod_cast hy2
          rw [ite_eq_left hy2']
          simp only [Option.some.injEq] at h
          subst b
          refine ⟨Or.inr hy2.ne,?_⟩
          have he := scale_sound _ (-1/2) _ (pi_bounds_sound p)
          push_cast at he
          convert he using 1
          ring
        next _ => contradiction

/-- Mathematical real-domain policy for pow: negative bases require an
    integral exponent (the floating exponent itself must be exactly integral);
    zero to negative powers is rejected. This is not a full IEEE pow table. -/
def powDomain (x y : ℚ) : Prop := 0 < x ∨ x < 0 ∧ y.den = 1 ∨ x = 0 ∧ 0 ≤ y

def powGeneral (x y : ℚ) (n : ℕ) : Option Bounds :=
  if 0 < x then powFull x y n
  else if x < 0 ∧ y.den = 1 then some ⟨x^y.num,x^y.num⟩
  else if x = 0 ∧ 0 ≤ y then
    if y = 0 then some ⟨1,1⟩ else some ⟨0,0⟩
  else none

theorem pow_general_sound (x y : ℚ) (n : ℕ) (b : Bounds) (h : powGeneral x y n = some b) :
    powDomain x y ∧ b.encloses ((x:ℝ)^(y:ℝ)) := by
  unfold powGeneral at h
  split at h
  next hx => exact ⟨Or.inl hx,(pow_full_sound _ _ _ _ h).2⟩
  next _ =>
    split at h
    next hy =>
      simp only [Option.some.injEq] at h
      subst b
      have he := (Rat.den_eq_one_iff y).mp hy.2
      have hey : (y:ℝ) = (y.num:ℝ) := by exact_mod_cast he.symm
      rw [hey,Real.rpow_intCast]
      refine ⟨Or.inr (Or.inl hy),?_⟩
      unfold Bounds.encloses
      push_cast
      exact ⟨le_rfl,le_rfl⟩
    next _ =>
      split at h
      next hx =>
        have hp : powDomain x y := Or.inr (Or.inr hx)
        rw [hx.1,Rat.cast_zero]
        split at h
        next hy =>
          simp only [Option.some.injEq] at h
          subst b
          rw [hy,Rat.cast_zero,Real.rpow_zero]
          exact ⟨by simpa [hx.1,hy] using hp,by norm_num [Bounds.encloses]⟩
        next hy =>
          simp only [Option.some.injEq] at h
          subst b
          rw [Real.zero_rpow (by exact_mod_cast hy)]
          exact ⟨by simpa [hx.1] using hp,by norm_num [Bounds.encloses]⟩
      next _ => contradiction

end AxiomADResearch.BranchDomainCertificates
