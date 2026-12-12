import NativeRoundedReverse
import IntegrationForwardNodesPolicy

/-! Scoped rounded SSA closure candidate. No automatic L4 promotion. -/
namespace AxiomADBatch.ScalarIntegration05
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem forward_list_shape (c : Code) (fuel i : Nat) (tr out : List Pair)
    (es saved : List rounded_ssa.Edges)
    (h : AxiomADBatch.ScalarIntegration03.forwardListRef c fuel i tr es = some (out,saved)) :
    out.length = tr.length + fuel ∧ saved.length = es.length + fuel ∧
    (∃ tail : List Pair, out = tr ++ tail) ∧
    (∃ tail : List rounded_ssa.Edges, saved = es ++ tail) := by
  induction fuel generalizing i tr es with
  | zero =>
    have he : (tr,es) = (out,saved) := Option.some.inj (by simpa only [AxiomADBatch.ScalarIntegration03.forwardListRef] using h)
    rcases Prod.mk.inj he with ⟨ht,hs⟩
    subst out; subst saved
    exact ⟨by simp, by simp, ⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | succ k ih =>
    by_cases hc : tr.length ≤ Usize.max
    · cases hn : c.val[i]? with
      | none => simp [AxiomADBatch.ScalarIntegration03.forwardListRef, hc, hn] at h
      | some n =>
        cases hz : AxiomADBatch.L4Wave1.localRef (Slice.from tr hc) n with
        | none => simp [AxiomADBatch.ScalarIntegration03.forwardListRef, hc, hn, hz] at h
        | some z =>
          have hs : AxiomADBatch.ScalarIntegration03.forwardListRef c k (i+1) (tr++[z.pair]) (es++[z.edges]) = some (out,saved) := by
            simpa [AxiomADBatch.ScalarIntegration03.forwardListRef, hc, hn, hz] using h
          obtain ⟨hl, he, ⟨t, ht⟩, ⟨s, hs'⟩⟩ := ih (i+1) (tr++[z.pair]) (es++[z.edges]) hs
          refine ⟨?_, ?_, ⟨[z.pair]++t, ?_⟩, ⟨[z.edges]++s, ?_⟩⟩
          · simp only [List.length_append, List.length_cons, List.length_nil] at hl
            omega
          · simp only [List.length_append, List.length_cons, List.length_nil] at he
            omega
          · simpa only [List.append_assoc] using ht
          · simpa only [List.append_assoc] using hs'
    · simp [AxiomADBatch.ScalarIntegration03.forwardListRef, hc] at h

end AxiomADBatch.ScalarIntegration05
