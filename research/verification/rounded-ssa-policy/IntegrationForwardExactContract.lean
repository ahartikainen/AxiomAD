import NativeRoundedReverse
import IntegrationForwardNodesPolicy
import IntegrationForwardNodesPrefix

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration03
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open AxiomADBatch.ScalarIntegration02

/-- On the same execution combine the complete rounded policy, numerical
    forward enclosure and exact preservation of the initial tape prefix. -/
theorem forward_exact_contract (x : Inputs) (c : Code) (tr : Tape)
    (hcap : x.length+c.length ≤ exact_ssa.MAX_NODES.val)
    (hinit : tr.length=x.length ∧ listMatches pairMatches tr.val (inputReal x)) :
    rounded_ssa.forward_nodes tr c ⦃ r =>
      r.map (fun v => (v.1.val,v.2.val)) = forwardListRef c c.length 0 tr.val [] ∧
      success r (fun v => forwardMatches x c c.length v.1 v.2 ∧
        ∃ suffix : List Pair, v.1.val=tr.val++suffix) ⦄ := by
  have hc : tr.length+c.length ≤ exact_ssa.MAX_NODES.val := by rw [hinit.1]; exact hcap
  exact WP.spec_and (forward_nodes_policy c tr hc) (forward_nodes_prefix x c tr hcap hinit)

end AxiomADBatch.ScalarIntegration03
