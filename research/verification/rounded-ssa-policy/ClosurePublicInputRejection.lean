import NativeRoundedReverse
import ClosureInputFinite
import IntegrationPublicForwardPolicy
import IntegrationPublicADPolicy

/-! Scoped rounded SSA closure candidate. No automatic L4 promotion. -/
namespace AxiomADBatch.ScalarIntegration05
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open AxiomADBatch.ScalarIntegration04
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem public_input_rejection (x : Inputs) (c : Code)
    (h : ¬ inputRangeFinite x x.length 0) :
    (rounded_ssa.rounded_ssa_forward x c ⦃ r => r = none ⦄) ∧
    (rounded_ssa.rounded_ssa_ad x c ⦃ r => r = none ⦄) := by
  have hi := (input_list_admission x x.length 0 []).mpr h
  have hf : forwardGraphRef x c = none := by
    unfold forwardGraphRef
    split <;> simp [hi]
  have ha : adGraphRef x c = none := by simp [adGraphRef, hf]
  constructor
  · apply WP.spec_mono (public_forward_policy x c)
    intro r hr
    rw [hf] at hr
    exact Option.map_eq_none_iff.mp hr
  · apply WP.spec_mono (public_ad_policy x c)
    intro r hr
    rw [ha] at hr
    exact Option.map_eq_none_iff.mp hr

end AxiomADBatch.ScalarIntegration05
