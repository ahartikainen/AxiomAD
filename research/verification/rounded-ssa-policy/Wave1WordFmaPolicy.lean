import NativeRoundedReverse
import Wave1RawFmaUnique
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

noncomputable def ref_fma (a b c : U64) : Option U64 := selectPolicy (wideFmaPost a.val b.val c.val)

theorem word_fma_policy (a b c : U64) : wide_rounded_arithmetic.wide_fma_words a b c ⦃ r => r = ref_fma a b c ⦄ := by
  apply WP.spec_mono (wide_fma_words_spec a b c)
  intro r hr
  exact reference_selection _ r hr (raw_fma_unique a.val b.val c.val)

end AxiomADBatch.L4Wave1
