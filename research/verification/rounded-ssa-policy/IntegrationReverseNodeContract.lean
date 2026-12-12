import NativeRoundedReverse
import IntegrationReverseNodeFrame

/-! Integration of audited exact native policies with existing numerical and structural contracts.
The proof batch is exploratory: no new official L4 lock is claimed. -/
namespace AxiomADBatch.ScalarIntegration01
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open AxiomADResearch AxiomADBatch.L4Wave1 AxiomADBatch.L4Bank1
open Aeneas Aeneas.Std Result native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

/-- Join exact native admission, structural preservation, and existing
real-valued reverse-jet correctness in a single postcondition. The three
matching hypotheses are the existing numerical spec's input invariant. -/
theorem reverse_node_contract (adj : Tape) (es : rounded_ssa.Edges) (seed : Pair)
    (real : RealTrace) (edges : List RealEdge) (realSeed : RealPair)
    (ha : listMatches pairMatches adj.val real) (he : edgesMatch es edges)
    (hs : pairMatches seed realSeed) :
    rounded_ssa.reverse_node adj es seed ⦃ r =>
      (r.map (fun v => v.val) = reverseNodeListRef adj.val es seed ∧
        ∀ out, r = some out → out.val.length = adj.val.length ∧
          ∀ i : Nat, untouched es i → out.val[i]? = adj.val[i]?) ∧
      NativeRoundedLocal.success r (fun out => out.length = adj.length ∧
        listMatches pairMatches out.val (nodeRef real edges realSeed)) ⦄ := by
  exact WP.spec_and (reverse_node_frame adj es seed)
    (reverse_node_spec adj es seed real edges realSeed ha he hs)

end AxiomADBatch.ScalarIntegration01
