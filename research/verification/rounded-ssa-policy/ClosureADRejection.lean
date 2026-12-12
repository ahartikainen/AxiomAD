import NativeRoundedReverse
import IntegrationPublicADPolicy

/-! Scoped rounded SSA closure candidate. No automatic L4 promotion. -/
namespace AxiomADBatch.ScalarIntegration05
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open AxiomADBatch.ScalarIntegration04
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem ad_reference_rejection (x : Inputs) (c : Code) :
    adGraphRef x c = none ↔ forwardGraphRef x c = none ∨
      ∃ (t : List Pair) (es : List rounded_ssa.Edges), forwardGraphRef x c = some (t,es) ∧
        AxiomADBatch.ScalarIntegration03.reverseGraphRef x.length es (initialAdjListRef t.length) = none := by
  unfold adGraphRef
  cases hf : forwardGraphRef x c with
  | none => simp
  | some z =>
    rcases z with ⟨tr,es⟩
    cases hr : AxiomADBatch.ScalarIntegration03.reverseGraphRef x.length es (initialAdjListRef tr.length) with
    | none =>
      constructor
      · intro _
        exact Or.inr ⟨tr,es,rfl,hr⟩
      · intro _
        simp [hr]
    | some out =>
      constructor
      · intro h
        simp [hr] at h
      · rintro (h | ⟨t,e,he,hout⟩)
        · contradiction
        · have hp : (tr,es) = (t,e) := Option.some.inj he
          rcases Prod.mk.inj hp with ⟨ht,hs⟩
          subst t; subst e
          rw [hr] at hout
          contradiction

end AxiomADBatch.ScalarIntegration05
