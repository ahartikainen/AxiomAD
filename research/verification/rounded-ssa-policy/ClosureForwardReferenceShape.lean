import NativeRoundedReverse
import IntegrationGuardedForwardPolicy
import ClosureInputShape
import ClosureForwardShape

/-! Scoped rounded SSA closure candidate. No automatic L4 promotion. -/
namespace AxiomADBatch.ScalarIntegration05
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open AxiomADBatch.ScalarIntegration04
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem forward_reference_shape (x : Inputs) (c : Code) (t : List Pair) (es : List rounded_ssa.Edges)
    (h : forwardGraphRef x c = some (t,es)) :
    0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
    t.length = x.length+c.length ∧ es.length = c.length ∧
    ∃ tr : List Pair, inputListRef x x.length 0 [] = some tr ∧ ∃ tail : List Pair, t = tr ++ tail := by
  by_cases hc : 0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val
  · cases hi : inputListRef x x.length 0 [] with
    | none => simp [forwardGraphRef, hc, hi] at h
    | some tr =>
      have hs : AxiomADBatch.ScalarIntegration03.forwardListRef c c.length 0 tr [] = some (t,es) := by
        simpa [forwardGraphRef, hc, hi] using h
      have hl := (input_list_shape x x.length 0 [] tr hi).1
      obtain ⟨ht,he,hp,_⟩ := forward_list_shape c c.length 0 tr t [] es hs
      refine ⟨hc.1,hc.2,?_,?_,tr,rfl,hp⟩
      · simpa using ht.trans (by simp at hl; rw [hl])
      · simpa using he
  · unfold forwardGraphRef at h
    rw [ite_eq_right hc] at h
    contradiction

end AxiomADBatch.ScalarIntegration05
