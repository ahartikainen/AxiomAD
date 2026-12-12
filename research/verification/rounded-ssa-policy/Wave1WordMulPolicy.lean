import NativeRoundedReverse
import Wave1RawMulUnique
import Wave1ReferenceSelection

/-! 151-native-admission: Equality to the independent raw-word policy, including all rejection paths.. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def ref_mul (a b : U64) : Option U64 := selectPolicy (mulPost a.val b.val)

theorem word_mul_policy (a b : U64) : rounded_arithmetic.rounded_mul_words a b ⦃ r => r = ref_mul a b ⦄ := by
  apply WP.spec_mono (rounded_mul_words_spec a b)
  intro r hr
  exact reference_selection _ r hr (raw_mul_unique a.val b.val)

end AxiomADBatch.L4Wave1
