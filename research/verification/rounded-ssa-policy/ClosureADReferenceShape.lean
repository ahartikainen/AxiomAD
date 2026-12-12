import NativeRoundedReverse
import ClosureADOutcomes
import ClosureForwardReferenceShape
import ClosureReverseShape

/-! Scoped rounded SSA closure candidate. No automatic L4 promotion. -/
namespace AxiomADBatch.ScalarIntegration05
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open AxiomADBatch.ScalarIntegration04
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem ad_reference_shape (x : Inputs) (c : Code) (t a : List Pair)
    (h : adGraphRef x c = some (t,a)) :
    0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
    t.length=x.length+c.length ∧ a.length=t.length := by
  obtain ⟨es,hf,hr⟩ := (ad_reference_outcomes x c t a).mp h
  obtain ⟨hn,hc,ht,he,_⟩ := forward_reference_shape x c t es hf
  have hl : (initialAdjListRef t.length).length = t.length := by simp [initialAdjListRef]
  have hs : x.length+es.length = (initialAdjListRef t.length).length := by rw [he,hl,ht]
  have ha : AxiomADBatch.ScalarIntegration03.reverseListRef x.length es es.length (initialAdjListRef t.length) = some a := by
    simpa [AxiomADBatch.ScalarIntegration03.reverseGraphRef, hs] using hr
  exact ⟨hn,hc,ht,(reverse_list_shape x.length es es.length _ a ha).trans hl⟩

end AxiomADBatch.ScalarIntegration05
