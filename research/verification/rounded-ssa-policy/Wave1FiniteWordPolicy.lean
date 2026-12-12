import NativeRoundedReverse
import Wave1ReferenceSelection

/-! 151-native-admission: finite-word-policy. Exploratory statement; not a native L4 certificate. -/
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

def finiteRef (w : U64) : Option U64 := if RoundedWordOrder.finite w.bv then some w else none

theorem finite_word_policy (w : U64) : rounded_ssa.finite w ⦃ r => r = finiteRef w ⦄ := by
  exact finite_spec w

end AxiomADBatch.L4Wave1
