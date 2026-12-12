import NativeRoundedReverse
import Wave1PartsUnique

/-! 151-native-admission: Strict positivity policy (not just nonnegative nominal value).. Exploratory statement; not a native L4 certificate. -/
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

theorem sqrt_domain_policy (b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.positive b ⦃ r => r = true ↔ 0 < RoundedWordOrder.rank b.lower.bv ⦄ := by
  exact NativeRoundedBoundsProof.positive_complete b

end AxiomADBatch.L4Wave1
