import NativeGuards

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeGuards

/-- The two branches describe both success and rejection, and no panic. -/
def boundedSpec (n : Nat) (o : Option Usize) : Prop :=
  match o with
  | some v => v.val = n ∧ n ≤ 1000000
  | none => 1000000 < n

private theorem limit_val : native_guards.LIMIT.val = 1000000 := by
  simp [native_guards.LIMIT]

private theorem limit_max : 1000000 ≤ Usize.max := by
  rw [← limit_val]
  scalar_tac

/-- All machine operands, including overflow and zero times the maximum. -/
theorem bounded_mul_spec (a b : Usize) :
    ∃ o, native_guards.bounded_mul a b = ok o ∧ boundedSpec (a.val * b.val) o := by
  have h := Usize.checked_mul_bv_spec a b
  cases hc : Usize.checked_mul a b with
  | none =>
    rw [hc] at h
    exact ⟨none, by simp [native_guards.bounded_mul,hc,Aeneas.Std.lift],
      lt_of_le_of_lt limit_max h⟩
  | some v =>
    rw [hc] at h
    by_cases hv : v.val ≤ native_guards.LIMIT.val
    · refine ⟨some v, by simp [native_guards.bounded_mul,hc,Aeneas.Std.lift,hv], h.2.1, ?_⟩
      have hh : v.val ≤ native_guards.LIMIT.val := hv
      rwa [h.2.1,limit_val] at hh
    · refine ⟨none, by simp [native_guards.bounded_mul,hc,Aeneas.Std.lift,hv], ?_⟩
      have hh : ¬ v.val ≤ native_guards.LIMIT.val := hv
      rw [h.2.1,limit_val] at hh
      exact Nat.lt_of_not_ge hh

theorem bounded_add_spec (a b : Usize) :
    ∃ o, native_guards.bounded_add a b = ok o ∧ boundedSpec (a.val + b.val) o := by
  have h := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b with
  | none =>
    rw [hc] at h
    exact ⟨none, by simp [native_guards.bounded_add,hc,Aeneas.Std.lift],
      lt_of_le_of_lt limit_max h⟩
  | some v =>
    rw [hc] at h
    by_cases hv : v.val ≤ native_guards.LIMIT.val
    · refine ⟨some v, by simp [native_guards.bounded_add,hc,Aeneas.Std.lift,hv], h.2.1, ?_⟩
      have hh : v.val ≤ native_guards.LIMIT.val := hv
      rwa [h.2.1,limit_val] at hh
    · refine ⟨none, by simp [native_guards.bounded_add,hc,Aeneas.Std.lift,hv], ?_⟩
      have hh : ¬ v.val ≤ native_guards.LIMIT.val := hv
      rw [h.2.1,limit_val] at hh
      exact Nat.lt_of_not_ge hh

/-- The relative index is in bounds on success, and is rejected exactly when
    the requested depth does not exist. No overflowing `r+1` is needed. -/
theorem reverse_index_spec (len r : Usize) :
    native_guards.reverse_index len r ⦃ o =>
      match o with
      | some v => r.val < len.val ∧ v.val = len.val - r.val - 1 ∧ v.val < len.val
      | none => len.val ≤ r.val ⦄ := by
  unfold native_guards.reverse_index
  split
  next h =>
    have hh : r.val < len.val := h
    step as ⟨i,hi,_⟩
    step as ⟨j,hj,_⟩
    omega
  next h =>
    simpa using (Nat.le_of_not_gt (show ¬ r.val < len.val from h))

/-- No floating-point primitive or rounding assumption is used to classify
    a binary64 word. The exponent test is over all 2^64 words. -/
theorem finite_word_spec (word : U64) :
    native_guards.finite_word word ⦃ r => r = decide (word.val / 4503599627370496 % 2048 ≠ 2047) ⦄ := by
  unfold native_guards.finite_word
  step as ⟨q,hq⟩
  step as ⟨r,hr⟩
  have hr' : r.val = word.val / 4503599627370496 % 2048 := by simpa [hq] using hr
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, hr']

/-- The raw-word positive domain guard is total. -/
theorem positive_word_spec (word : U64) :
    native_guards.positive_finite_word word ⦃ r =>
      r = decide (0 < word.val ∧ word.val < 9218868437227405312) ⦄ := by
  unfold native_guards.positive_finite_word
  split <;> simp_all

/-- The reciprocal domain guard is total, using magnitude bits so both
    signs of zero are rejected. -/
theorem nonzero_word_spec (word : U64) :
    native_guards.nonzero_finite_word word ⦃ r =>
      r = decide (0 < word.val % 9223372036854775808 ∧
        word.val % 9223372036854775808 < 9218868437227405312) ⦄ := by
  unfold native_guards.nonzero_finite_word
  step as ⟨m,hm⟩
  split <;> simp_all

end AxiomADResearch.NativeGuards
