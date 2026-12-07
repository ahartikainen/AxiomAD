import NativeGuardsProof
import Binary64Certificate

open Aeneas Aeneas.Std

namespace AxiomADResearch.NativeBinary64Refinement
open NativeGuards Binary64Certificate

/-- The actual Rust argument is a 64-bit machine word, so the exact decoder's
    word-width precondition is discharged rather than assumed. -/
def fields (w : U64) : Fields :=
  fromBits ⟨w.val, by exact w.hBounds⟩

/-- The extracted Rust finite guard accepts iff the reference decoder returns
    a rational, with no assumptions about an IEEE arithmetic operation. -/
theorem finite_decode (w : U64) :
    native_guards.finite_word w ⦃ r => r = (decode (fields w)).isSome ⦄ := by
  apply WP.spec_mono (finite_word_spec w)
  intro r hr
  rw [hr]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,finite_iff]
  rfl

/-- A successful extracted logarithm guard is equivalent to a strictly
    positive exact rational decoding, including the smallest subnormal. -/
theorem positive_decode (w : U64) :
    native_guards.positive_finite_word w ⦃ r =>
      r = true ↔ ∃ x : ℚ, decode (fields w) = some x ∧ 0 < x ⦄ := by
  apply WP.spec_mono (positive_word_spec w)
  intro r hr
  rw [hr,decide_eq_true_eq]
  exact (word_positive_iff ⟨w.val,by exact w.hBounds⟩).symm

/-- A successful extracted reciprocal guard is equivalent to a finite,
    nonzero exact rational decoding. Both signed zeros are rejected. -/
theorem nonzero_decode (w : U64) :
    native_guards.nonzero_finite_word w ⦃ r =>
      r = true ↔ ∃ x : ℚ, decode (fields w) = some x ∧ x ≠ 0 ⦄ := by
  apply WP.spec_mono (nonzero_word_spec w)
  intro r hr
  rw [hr,decide_eq_true_eq]
  exact (word_nonzero_iff ⟨w.val,by exact w.hBounds⟩).symm

end AxiomADResearch.NativeBinary64Refinement
