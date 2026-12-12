import NativeRoundedReverse
import Wave1PartsUnique

/-! 151-native-admission: Both encodings of zero participate in the division admission rule.. Exploratory statement; not a native L4 certificate. -/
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

theorem division_zero_policy (b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.contains_zero b ⦃ r =>
    r = true ↔ RoundedWordOrder.rank b.lower.bv ≤ 0 ∧ 0 ≤ RoundedWordOrder.rank b.upper.bv ⦄ := by
  simpa [NativeRoundedBoundsProof.containsRank] using NativeRoundedBoundsProof.contains_zero_complete b

end AxiomADBatch.L4Wave1
