import NativeRoundedReverse
import Wave1BoundsPolicy

/-! 151-native-admission: neg-word-policy. Exploratory statement; not a native L4 certificate. -/
namespace AxiomADBatch.L4Wave1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
open AxiomADResearch
open Aeneas Aeneas.Std Result native_guards
open NativeBinary64Cells NativeBinary64Rounding NativeRoundedArithmeticProof NativeWideRoundedProof
open NativeRoundedEndpointProof NativeRoundedAddSub NativeRoundedMul NativeRoundedDiv NativeRoundedFmaSqrt
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

def negWordRef (a : U64) := fromIndex (NativeNegateWord.flipped a.val)

theorem neg_word_policy (a : U64) : negate_word a ⦃ r => r = negWordRef a ⦄ := by
  apply WP.spec_mono (NativeNegateWord.negate_word_spec a)
  intro r hr
  apply UScalar.eq_of_val_eq
  rw [hr]
  unfold negWordRef fromIndex fromWord
  change NativeNegateWord.flipped a.val = (BitVec.ofNat 64 (NativeNegateWord.flipped a.val)).toNat
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt]
  exact NativeNegateWord.flipped_bounds a.val (show a.val < 18446744073709551616 from a.hBounds)

end AxiomADBatch.L4Wave1
