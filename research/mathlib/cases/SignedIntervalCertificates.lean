import ElementaryRangeCertificates

namespace AxiomADResearch.SignedIntervalCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates

/-- The hull of all four endpoint products is valid for any signs. -/
def product (a b : Bounds) : Bounds :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

theorem product_sound (a b : Bounds) (x y : ℝ) (ha : a.encloses x) (hb : b.encloses y) :
    (product a b).encloses (x*y) := by
  unfold product Bounds.encloses
  push_cast
  have low (z : ℝ) : min (z*(b.lo : ℝ)) (z*(b.hi : ℝ)) ≤ z*y := by
    by_cases hz : 0 ≤ z
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hb.1 hz)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb.2 (le_of_not_ge hz))
  have high (z : ℝ) : z*y ≤ max (z*(b.lo : ℝ)) (z*(b.hi : ℝ)) := by
    by_cases hz : 0 ≤ z
    · exact (mul_le_mul_of_nonneg_left hb.2 hz).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hb.1 (le_of_not_ge hz)).trans (le_max_left _ _)
  by_cases hy : 0 ≤ y
  · exact ⟨(min_le_left _ _).trans ((low _).trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans ((high _).trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((low _).trans (mul_le_mul_of_nonpos_right ha.2 (le_of_not_ge hy))),
      (mul_le_mul_of_nonpos_right ha.1 (le_of_not_ge hy)).trans ((high _).trans (le_max_left _ _))⟩

/-- Reciprocal rejects intervals containing zero, including exact zero. -/
def reciprocal (a : Bounds) : Option Bounds :=
  if 0 < a.lo ∨ a.hi < 0 then some ⟨1/a.hi,1/a.lo⟩ else none

theorem reciprocal_sound (a b : Bounds) (x : ℝ) (ha : a.encloses x)
    (h : reciprocal a = some b) : x ≠ 0 ∧ b.encloses (1/x) := by
  unfold reciprocal at h
  split at h
  next hs =>
    simp only [Option.some.injEq] at h
    subst b
    rcases hs with hp | hn
    · have hp' : 0 < (a.lo : ℝ) := by exact_mod_cast hp
      exact ⟨(hp'.trans_le ha.1).ne',inv_pos_sound a x ha hp⟩
    · have hn' : (a.hi : ℝ) < 0 := by exact_mod_cast hn
      have hx : x < 0 := ha.2.trans_lt hn'
      refine ⟨hx.ne,?_⟩
      unfold Bounds.encloses
      push_cast
      exact ⟨one_div_le_one_div_of_neg_of_le hn' ha.2,one_div_le_one_div_of_neg_of_le hx ha.1⟩
  next _ => contradiction

def quotient (a b : Bounds) : Option Bounds := (reciprocal b).map (product a)

theorem quotient_sound (a b c : Bounds) (x y : ℝ) (ha : a.encloses x) (hb : b.encloses y)
    (h : quotient a b = some c) : y ≠ 0 ∧ c.encloses (x/y) := by
  unfold quotient at h
  cases hr : reciprocal b <;> simp [hr] at h
  next d =>
    subst c
    obtain ⟨hp,he⟩ := reciprocal_sound _ _ y hb hr
    exact ⟨hp,by simpa only [div_eq_mul_inv,one_div,one_mul] using product_sound a d x (1/y) ha he⟩

def widen (a : Bounds) (e : ℚ) : Bounds := ⟨a.lo-e,a.hi+e⟩

theorem widen_sound (a : Bounds) (e : ℚ) (x y : ℝ) (ha : a.encloses x)
    (h : |y-x| ≤ (e : ℝ)) : (widen a e).encloses y := by
  unfold widen Bounds.encloses
  push_cast
  have h' := abs_le.mp h
  exact ⟨by linarith only [ha.1,h'.1],by linarith only [ha.2,h'.2]⟩

theorem around_sound (c e : ℚ) (x : ℝ) (h : |x-(c : ℝ)| ≤ (e : ℝ)) :
    (Bounds.around c e).encloses x := by
  unfold Bounds.around Bounds.encloses
  push_cast
  have h' := abs_le.mp h
  exact ⟨by linarith only [h'.1],by linarith only [h'.2]⟩

end AxiomADResearch.SignedIntervalCertificates
