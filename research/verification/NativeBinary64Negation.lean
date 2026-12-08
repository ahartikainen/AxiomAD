import NativeNegateWord
import Binary64Certificate

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeBinary64Negation
open native_guards Binary64Certificate NativeNegateWord

private def flipFin (w : Fin 18446744073709551616) : Fin 18446744073709551616 :=
  ⟨flipped w.val,flipped_bounds _ w.isLt⟩

theorem flipped_exponent (w : Fin 18446744073709551616) :
    (fromBits (flipFin w)).exponent = (fromBits w).exponent := by
  apply Fin.ext
  have hw := w.isLt
  simp only [fromBits,flipFin,flipped,sign]
  by_cases h : w.val < 9223372036854775808 <;> simp only [h,ite_true,ite_false] <;> omega

theorem flipped_fraction (w : Fin 18446744073709551616) :
    (fromBits (flipFin w)).fraction = (fromBits w).fraction := by
  apply Fin.ext
  have hw := w.isLt
  simp only [fromBits,flipFin,flipped,sign]
  by_cases h : w.val < 9223372036854775808 <;> simp only [h,ite_true,ite_false] <;> omega

theorem flipped_sign (w : Fin 18446744073709551616) :
    (fromBits (flipFin w)).negative = !(fromBits w).negative := by
  have hw := w.isLt
  simp only [fromBits,flipFin,flipped,sign]
  by_cases h : w.val < 9223372036854775808
  · have h1 : 9223372036854775808 ≤ w.val + 9223372036854775808 := by omega
    have h2 : ¬ 9223372036854775808 ≤ w.val := by omega
    simp [h,h1,h2]
  · have h1 : ¬ 9223372036854775808 ≤ w.val - 9223372036854775808 := by omega
    have h2 : 9223372036854775808 ≤ w.val := by omega
    simp [h,h1,h2]

theorem flipped_decode (w : Fin 18446744073709551616) :
    decode (fromBits (flipFin w)) = (decode (fromBits w)).map Neg.neg := by
  have he := flipped_exponent w
  have hf := flipped_fraction w
  have hs := flipped_sign w
  have hm : magnitude (fromBits (flipFin w)) = magnitude (fromBits w) := by
    simp only [magnitude,he,hf]
  unfold decode
  rw [he,hs,hm]
  split
  · rfl
  · cases (fromBits w).negative <;> simp

/-- Exact, zero-error rational negation of every finite binary64 input;
    nonfinite words are still nonfinite. Signed-zero bits are preserved as
    a sign flip by the stronger word contract. -/
theorem negate_word_decode (w : U64) :
    negate_word w ⦃ r =>
      decode (fromBits ⟨r.val,r.hBounds⟩) =
        (decode (fromBits ⟨w.val,w.hBounds⟩)).map Neg.neg ⦄ := by
  apply WP.spec_mono (negate_word_spec w)
  intro r hr
  have hh : (⟨r.val,r.hBounds⟩ : Fin 18446744073709551616) =
      flipFin ⟨w.val,w.hBounds⟩ := Fin.ext hr
  rw [hh]
  exact flipped_decode _

end AxiomADResearch.NativeBinary64Negation
