import NativeRoundedReverse
import IntegrationReverseRefFrame
import BankReverseNodePolicy

/-! Integration of audited exact native policies with existing numerical and structural contracts.
The proof batch is exploratory: no new official L4 lock is claimed. -/
namespace AxiomADBatch.ScalarIntegration01
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open AxiomADResearch AxiomADBatch.L4Wave1 AxiomADBatch.L4Bank1
open Aeneas Aeneas.Std Result native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

/-- The extracted reverse-node operation returns exactly its ordered list
policy; on success it preserves the arena length and all non-target slots. -/
theorem reverse_node_frame (adj : Tape) (es : rounded_ssa.Edges) (seed : Pair) :
    rounded_ssa.reverse_node adj es seed ⦃ r =>
      r.map (fun v => v.val) = reverseNodeListRef adj.val es seed ∧
      ∀ out, r = some out → out.val.length = adj.val.length ∧
        ∀ i : Nat, untouched es i → out.val[i]? = adj.val[i]? ⦄ := by
  apply WP.spec_mono (reverse_node_policy adj es seed)
  intro r h
  refine ⟨h, ?_⟩
  intro out hr
  have h' : reverseNodeListRef adj.val es seed = some out.val := by
    rw [hr] at h
    exact h.symm
  exact reverse_ref_frame adj.val out.val es seed h'

end AxiomADBatch.ScalarIntegration01
