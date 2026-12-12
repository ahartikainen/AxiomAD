import NativeRoundedReverse
import Wave1WordFmaPolicy
import Wave1FiniteWordPolicy

/-! 151-native-admission: fma-endpoint-policy. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def fmaEndpointRef (a b c : U64) : Option U64 := (ref_fma a b c).bind finiteRef

theorem fma_endpoint_policy (a b c : U64) : rounded_ssa.fma_endpoint a b c ⦃ r => r = fmaEndpointRef a b c ⦄ := by
  unfold rounded_ssa.fma_endpoint fmaEndpointRef
  apply WP.spec_bind (word_fma_policy a b c)
  intro r hr
  rw [← hr]
  cases r with
  | none => simp [WP.spec_ok]
  | some w => exact finite_word_policy w

end AxiomADBatch.L4Wave1
