import NativeRoundedReverse
import Wave1BoundsPolicy

/-! 151-native-admission: min-word-policy. Exploratory statement; not a native L4 certificate. -/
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

def minRef (a b : U64) : U64 := fromWord (RoundedWordOrder.minWord a.bv b.bv)

theorem min_word_policy (a b : U64) : rounded_ssa.min_word a b ⦃ r => r = minRef a b ⦄ := by
  apply WP.spec_mono (min_spec a b)
  intro r h
  cases r
  simp_all [minRef,fromWord]

end AxiomADBatch.L4Wave1
