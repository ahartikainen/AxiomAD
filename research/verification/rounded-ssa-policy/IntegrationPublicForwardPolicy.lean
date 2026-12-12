import NativeRoundedReverse
import IntegrationGuardedForwardPolicy

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration04
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- Exact public forward result, including every rejection admitted by the
    independently defined guarded reference. -/
theorem public_forward_policy (x : Inputs) (c : Code) : rounded_ssa.rounded_ssa_forward x c ⦃ r =>
    r.map (fun v => v.val) = (forwardGraphRef x c).map Prod.fst ⦄ := by
  unfold rounded_ssa.rounded_ssa_forward
  apply WP.spec_bind (guarded_forward_policy x c)
  intro o ho
  rw [← ho]
  cases o with
  | none => exact (WP.spec_ok _).mpr rfl
  | some z =>
    rcases z with ⟨t,e⟩
    exact (WP.spec_ok _).mpr rfl

end AxiomADBatch.ScalarIntegration04
