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

theorem ad_reference_outcomes (x : Inputs) (c : Code) (t a : List Pair) :
    adGraphRef x c = some (t,a) ↔ ∃ es : List rounded_ssa.Edges,
      forwardGraphRef x c = some (t,es) ∧
      AxiomADBatch.ScalarIntegration03.reverseGraphRef x.length es (initialAdjListRef t.length) = some a := by
  unfold adGraphRef
  cases hf : forwardGraphRef x c with
  | none => simp
  | some z =>
    rcases z with ⟨tr,es⟩
    cases hr : AxiomADBatch.ScalarIntegration03.reverseGraphRef x.length es (initialAdjListRef tr.length) with
    | none =>
      constructor
      · intro h
        simp only [Option.bind_some, hr, Option.map_none] at h
        contradiction
      · rintro ⟨e,he,hout⟩
        have hp : (tr,es) = (t,e) := Option.some.inj he
        rcases Prod.mk.inj hp with ⟨ht,hs⟩
        subst t; subst e
        rw [hr] at hout
        contradiction
    | some out =>
      constructor
      · intro h
        have he : (tr,out) = (t,a) := Option.some.inj (by simpa [hr] using h)
        rcases Prod.mk.inj he with ⟨ht,ha⟩
        subst t; subst a
        exact ⟨es,rfl,hr⟩
      · rintro ⟨e,he,hout⟩
        have hp : (tr,es) = (t,e) := Option.some.inj he
        rcases Prod.mk.inj hp with ⟨ht,hs⟩
        subst t; subst e
        rw [hr] at hout
        have ha : out = a := Option.some.inj hout
        subst a
        simp [hr]

end AxiomADBatch.ScalarIntegration05
