import NativeRoundedReverse
import IntegrationInputTracePolicy

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration04
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- Exact input words together with the original numerical enclosure and
    length invariant. The latter is not assumed from the caller. -/
theorem input_trace_contract (x : Inputs) : rounded_ssa.input_trace x ⦃ r =>
    r.map (fun v => v.val) = inputListRef x x.length 0 [] ∧
    success r (fun t => t.length=x.length ∧ listMatches pairMatches t.val (inputReal x)) ⦄ := by
  exact WP.spec_and (input_trace_policy x) (input_spec x)

end AxiomADBatch.ScalarIntegration04
