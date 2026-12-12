import NativeRoundedReverse
import Wave1IntervalHullPolicy

/-! 151-native-admission: interval-mul-policy. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def interval_mul (a b : rounded_ssa.BoundedWord) := interval_hull a b false

theorem interval_mul_policy (a b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.mul a b ⦃ r => r = interval_mul a b ⦄ := by
  exact interval_hull_policy a b false

end AxiomADBatch.L4Wave1
