import NativeRoundedReverse
import IntegrationReversePolicy
import IntegrationReverseContract

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration03
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open AxiomADBatch.ScalarIntegration02

/-- On the same guarded reverse execution combine exact result equality
    with structural frame and real-valued recurrence enclosure. -/
theorem reverse_exact_contract (inputs : Usize) (edges : Slice rounded_ssa.Edges) (adj : Tape)
    (es : RealEdges) (a : RealTrace) (hv : inputs.val+edges.length=adj.length)
    (he : listMatches edgesMatch edges.val es) (ha : listMatches pairMatches adj.val a) :
    rounded_ssa.reverse inputs edges adj ⦃ r =>
      r.map (fun v => v.val) = reverseGraphRef inputs.val edges.val adj.val ∧
      success r (fun out => out.length=adj.length ∧
        (∀ q : Nat, untouchedAcross edges q → out.val[q]? = adj.val[q]?) ∧
        listMatches pairMatches out.val (reversePrefix inputs.val edges.length es a edges.length)) ⦄ := by
  exact WP.spec_and (reverse_policy inputs edges adj) (reverse_contract inputs edges adj es a hv he ha)

end AxiomADBatch.ScalarIntegration03
