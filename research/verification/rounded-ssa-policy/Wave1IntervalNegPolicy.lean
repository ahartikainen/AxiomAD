import NativeRoundedReverse
import Wave1NegWordPolicy

/-! 151-native-admission: interval-neg-policy. Exploratory statement; not a native L4 certificate. -/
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

def interval_neg (a : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord :=
  {estimate := negWordRef a.estimate, lower := negWordRef a.upper, upper := negWordRef a.lower}

theorem interval_neg_policy (a : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.neg a ⦃ r => r = interval_neg a ⦄ := by
  unfold rounded_ssa.BoundedWord.neg interval_neg
  apply WP.spec_bind (neg_word_policy a.estimate)
  intro e he; subst e
  apply WP.spec_bind (neg_word_policy a.upper)
  intro u hu; subst u
  apply WP.spec_bind (neg_word_policy a.lower)
  intro l hl; subst l
  simp [WP.spec_ok]

end AxiomADBatch.L4Wave1
