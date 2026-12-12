import NativeRoundedReverse
import Wave1WordMulPolicy
import Wave1WordDivPolicy
import Wave1FiniteWordPolicy

/-! 151-native-admission: endpoint-policy. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def endpointRef (a b : U64) (divide : Bool) : Option U64 :=
  (if divide then ref_div a b else ref_mul a b).bind finiteRef

theorem endpoint_policy (a b : U64) (divide : Bool) : rounded_ssa.endpoint a b divide ⦃ r => r = endpointRef a b divide ⦄ := by
  cases divide with
  | false =>
    unfold rounded_ssa.endpoint endpointRef
    simp only [Bool.false_eq_true,ite_false]
    apply WP.spec_bind (word_mul_policy a b)
    intro r hr
    rw [← hr]
    cases r with
    | none => simp [WP.spec_ok]
    | some w => exact finite_word_policy w
  | true =>
    unfold rounded_ssa.endpoint endpointRef
    simp only [ite_true]
    apply WP.spec_bind (word_div_policy a b)
    intro r hr
    rw [← hr]
    cases r with
    | none => simp [WP.spec_ok]
    | some w => exact finite_word_policy w

end AxiomADBatch.L4Wave1
