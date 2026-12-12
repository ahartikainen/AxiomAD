import NativeRoundedReverse
import IntegrationReverseFrame

/-! Integration over the actual extracted rounded SSA traversal. These are
    exploratory contracts, not new official L4 certification locks. -/
namespace AxiomADBatch.ScalarIntegration02
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open AxiomADBatch.ScalarIntegration01
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- On the same native reverse execution, combine the structural frame
    guarantee and the independently audited real recurrence enclosure. -/
theorem reverse_contract (inputs : Usize) (edges : Slice rounded_ssa.Edges) (adj : Tape)
    (es : RealEdges) (a : RealTrace) (hv : inputs.val+edges.length=adj.length)
    (he : listMatches edgesMatch edges.val es) (ha : listMatches pairMatches adj.val a) :
    rounded_ssa.reverse inputs edges adj ⦃ o => success o (fun out =>
      out.length=adj.length ∧
      (∀ q : Nat, untouchedAcross edges q → out.val[q]? = adj.val[q]?) ∧
      listMatches pairMatches out.val (reversePrefix inputs.val edges.length es a edges.length)) ⦄ := by
  apply WP.spec_mono (WP.spec_and (reverse_frame inputs edges adj hv)
    (reverse_spec inputs edges adj es a hv he ha))
  intro o ho out hout
  exact ⟨(ho.1 out hout).1, (ho.1 out hout).2, (ho.2 out hout).2⟩

end AxiomADBatch.ScalarIntegration02
