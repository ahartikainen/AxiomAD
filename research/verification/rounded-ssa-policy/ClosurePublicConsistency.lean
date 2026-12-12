import NativeRoundedReverse
import ClosureADOutcomes
import IntegrationPublicForwardPolicy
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

theorem public_consistency (x : Inputs) (c : Code) :
    (do
      let f ← rounded_ssa.rounded_ssa_forward x c
      let a ← rounded_ssa.rounded_ssa_ad x c
      pure (f,a)) ⦃ r =>
        (∀ v, r.2 = some v → r.1.map (fun t => t.val) = some v.1.val) ∧
        (r.1 = none → r.2 = none) ⦄ := by
  apply WP.spec_bind (public_forward_policy x c)
  intro f hf
  apply WP.spec_bind (public_ad_policy x c)
  intro a ha
  apply (WP.spec_ok _).mpr
  constructor
  · intro v hv
    change a = some v at hv
    have h : adGraphRef x c = some (v.1.val,v.2.val) := by rw [← ha,hv]; rfl
    obtain ⟨es,he,_⟩ := (ad_reference_outcomes x c v.1.val v.2.val).mp h
    simpa [he] using hf
  · intro hn
    change f = none at hn
    cases ha' : a with
    | none => rfl
    | some v =>
      have h : adGraphRef x c = some (v.1.val,v.2.val) := by rw [← ha,ha']; rfl
      obtain ⟨es,he,_⟩ := (ad_reference_outcomes x c v.1.val v.2.val).mp h
      rw [hn,he] at hf
      contradiction

end AxiomADBatch.ScalarIntegration05
