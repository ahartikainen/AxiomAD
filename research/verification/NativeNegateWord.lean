import NativeGuards

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeNegateWord
open native_guards

def sign : Nat := 9223372036854775808

def flipped (n : Nat) : Nat := if n < sign then n + sign else n - sign

theorem negate_word_spec (w : U64) :
    negate_word w ⦃ r => r.val = flipped w.val ⦄ := by
  have hs : (9223372036854775808#u64).val = sign := by decide
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hw : w.val < 18446744073709551616 := w.hBounds
  unfold negate_word flipped
  split
  next h =>
    have hh : (9223372036854775808#u64).val ≤ w.val := h
    have hb : sign ≤ w.val := by rwa [hs] at hh
    apply WP.spec_mono (U64.sub_spec (x := w) (y := 9223372036854775808#u64) (by rwa [hs]))
    intro r hr
    rw [hr.1,hs,ite_eq_right (Nat.not_lt.mpr hb)]
  next h =>
    have hb : w.val < sign := by
      have hh : ¬ (9223372036854775808#u64).val ≤ w.val := h
      rw [hs] at hh
      omega
    have bound : w.val + (9223372036854775808#u64).val ≤ U64.max := by
      rw [hs,hmax]
      unfold sign at *
      omega
    apply WP.spec_mono (U64.add_spec (x := w) (y := 9223372036854775808#u64) bound)
    intro r hr
    rw [hr,hs,ite_eq_left hb]

theorem flipped_bounds (n : Nat) (hn : n < 18446744073709551616) :
    flipped n < 18446744073709551616 := by
  unfold flipped sign
  split <;> omega

theorem flipped_involution (n : Nat) (hn : n < 18446744073709551616) :
    flipped (flipped n) = n := by
  unfold flipped sign
  split <;> split <;> omega

theorem flipped_magnitude_word (n : Nat) (hn : n < 18446744073709551616) :
    flipped n % sign = n % sign := by
  unfold flipped sign
  split <;> omega

end AxiomADResearch.NativeNegateWord
