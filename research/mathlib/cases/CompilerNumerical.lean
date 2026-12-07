import CompilerScalarLaws

namespace AxiomADResearch.CompilerNumerical

/-- Interval endpoints are mathematical reals. An implementation must
represent them exactly or round them outward. -/
structure Interval where
  lo : Real
  hi : Real

def Interval.contains (a : Interval) (x : Real) : Prop := a.lo ≤ x ∧ x ≤ a.hi
noncomputable def Interval.add (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩
noncomputable def Interval.neg (a : Interval) : Interval := ⟨-a.hi,-a.lo⟩
noncomputable def Interval.mul (a b : Interval) : Interval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

theorem add_sound (a b : Interval) (x y : Real) (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x+y) := ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
theorem neg_sound (a : Interval) (x : Real) (hx : a.contains x) :
    a.neg.contains (-x) := ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

private theorem segment (l u x c : Real) (hl : l ≤ x) (hu : x ≤ u) :
    min (l*c) (u*c) ≤ x*c ∧ x*c ≤ max (l*c) (u*c) := by
  by_cases hc : 0 ≤ c
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hc),
      (mul_le_mul_of_nonneg_right hu hc).trans (le_max_right _ _)⟩
  · have hc' : c ≤ 0 := le_of_lt (lt_of_not_ge hc)
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu hc'),
      (mul_le_mul_of_nonpos_right hl hc').trans (le_max_left _ _)⟩

theorem mul_sound (a b : Interval) (x y : Real) (hx : a.contains x) (hy : b.contains y) :
    (a.mul b).contains (x*y) := by
  have h := segment a.lo a.hi x y hx.1 hx.2
  have h1 := segment b.lo b.hi y a.lo hy.1 hy.2
  have h2 := segment b.lo b.hi y a.hi hy.1 hy.2
  rw [mul_comm y a.lo,mul_comm b.lo a.lo,mul_comm b.hi a.lo] at h1
  rw [mul_comm y a.hi,mul_comm b.lo a.hi,mul_comm b.hi a.hi] at h2
  exact ⟨(le_min ((min_le_left _ _).trans h1.1) ((min_le_right _ _).trans h2.1)).trans h.1,
    h.2.trans (max_le (h1.2.trans (le_max_left _ _)) (h2.2.trans (le_max_right _ _)))⟩

/-- The interval excludes zero on either side. Reciprocal is decreasing on
both components of its domain. -/
noncomputable def Interval.inv (a : Interval) : Interval := ⟨a.hi⁻¹,a.lo⁻¹⟩
theorem inv_sound (a : Interval) (x : Real) (hx : a.contains x) (h : 0 < a.lo ∨ a.hi < 0) :
    a.inv.contains x⁻¹ := by
  rcases h with hp | hn
  · exact ⟨inv_anti₀ (hp.trans_le hx.1) hx.2,inv_anti₀ hp hx.1⟩
  · exact ⟨(inv_le_inv_of_neg hn (hx.2.trans_lt hn)).mpr hx.2,(inv_le_inv_of_neg (hx.2.trans_lt hn) (hx.1.trans_lt (hx.2.trans_lt hn))).mpr hx.1⟩

noncomputable def Interval.exp (a : Interval) : Interval := ⟨Real.exp a.lo,Real.exp a.hi⟩
noncomputable def Interval.log (a : Interval) : Interval := ⟨Real.log a.lo,Real.log a.hi⟩
theorem exp_sound (a : Interval) (x : Real) (hx : a.contains x) : a.exp.contains (Real.exp x) :=
  ⟨Real.exp_le_exp.mpr hx.1,Real.exp_le_exp.mpr hx.2⟩
theorem log_sound (a : Interval) (x : Real) (hx : a.contains x) (hp : 0 < a.lo) : a.log.contains (Real.log x) :=
  ⟨Real.log_le_log hp hx.1,Real.log_le_log (hp.trans_le hx.1) hx.2⟩

def widen (_a : Interval) (l u : Real) : Interval := ⟨l,u⟩
/-- Certified endpoint evaluations can be substituted for exact transcendental
endpoints. This is not a certificate for any particular libm. -/
theorem widen_sound (a : Interval) (x l u : Real) (hx : a.contains x) (hl : l ≤ a.lo) (hu : a.hi ≤ u) :
    (widen a l u).contains x := ⟨hl.trans hx.1,hx.2.trans hu⟩

/-- A posteriori certificate: if an independent interval encloses the exact
answer, its two endpoints bound the error of any proposed numerical result. -/
noncomputable def errorBound (a : Interval) (y : Real) : Real := max |y-a.lo| |y-a.hi|
theorem error_bound (a : Interval) (x y : Real) (hx : a.contains x) : |y-x| ≤ errorBound a y := by
  apply abs_le.mpr
  constructor
  · have h := neg_abs_le (y-a.hi)
    have hb : |y-a.hi| ≤ errorBound a y := le_max_right _ _
    linarith [hx.2]
  · have h := le_abs_self (y-a.lo)
    have hb : |y-a.lo| ≤ errorBound a y := le_max_left _ _
    linarith [hx.1]

theorem tolerance_gate (a : Interval) (x y tol : Real) (hx : a.contains x) (ht : errorBound a y ≤ tol) :
    |y-x| ≤ tol := (error_bound a x y hx).trans ht

end AxiomADResearch.CompilerNumerical
