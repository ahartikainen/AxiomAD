import NativeRoundedReverse
import IntegrationReverseLoopPolicy
import IntegrationReverseRefFrame

/-! Scoped rounded SSA closure candidate. No automatic L4 promotion. -/
namespace AxiomADBatch.ScalarIntegration05
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem reverse_list_shape (inputs : Nat) (edges : List rounded_ssa.Edges)
    (fuel : Nat) (adj out : List Pair)
    (h : AxiomADBatch.ScalarIntegration03.reverseListRef inputs edges fuel adj = some out) :
    out.length = adj.length := by
  induction fuel generalizing adj with
  | zero =>
    have he : adj = out := Option.some.inj (by simpa only [AxiomADBatch.ScalarIntegration03.reverseListRef] using h)
    rw [he]
  | succ k ih =>
    cases ha : adj[inputs+k]? with
    | none => simp [AxiomADBatch.ScalarIntegration03.reverseListRef, ha] at h
    | some seed =>
      cases he : edges[k]? with
      | none => simp [AxiomADBatch.ScalarIntegration03.reverseListRef, ha, he] at h
      | some es =>
        cases hz : AxiomADBatch.L4Bank1.reverseNodeListRef adj es seed with
        | none => simp [AxiomADBatch.ScalarIntegration03.reverseListRef, ha, he, hz] at h
        | some a =>
          have hs : AxiomADBatch.ScalarIntegration03.reverseListRef inputs edges k a = some out := by
            simpa [AxiomADBatch.ScalarIntegration03.reverseListRef, ha, he, hz] using h
          exact (ih a hs).trans (AxiomADBatch.ScalarIntegration01.reverse_ref_frame adj a es seed hz).1

end AxiomADBatch.ScalarIntegration05
