import NativeRoundedReverse
import Wave1BoundsPolicy

/-! 151-native-admission: max-word-policy. Exploratory statement; not a native L4 certificate. -/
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

def maxRef (a b : U64) : U64 := fromWord (RoundedWordOrder.maxWord a.bv b.bv)

theorem max_word_policy (a b : U64) : rounded_ssa.max_word a b ⦃ r => r = maxRef a b ⦄ := by
  apply WP.spec_mono (max_spec a b)
  intro r h
  cases r
  simp_all [maxRef,fromWord]

end AxiomADBatch.L4Wave1
