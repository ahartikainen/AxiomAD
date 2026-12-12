import NativeRoundedReverse
import IntegrationGuardedForwardPolicy
import IntegrationInitialAdjContract
import IntegrationReversePolicy

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration04
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open AxiomADBatch.ScalarIntegration03

/-- Complete pure rounded AD evaluator. It constructs its own output seed,
    runs the independent guarded forward reference, then the independent
    reverse reference, propagating rejection at either stage. -/
noncomputable def adGraphRef (x : Inputs) (c : Code) : Option (List Pair × List Pair) :=
  (forwardGraphRef x c).bind (fun z =>
    (reverseGraphRef x.length z.2 (initialAdjListRef z.1.length)).map (fun a => (z.1,a)))

theorem public_ad_policy (x : Inputs) (c : Code) : rounded_ssa.rounded_ssa_ad x c ⦃ r =>
    r.map (fun v => (v.1.val,v.2.val)) = adGraphRef x c ⦄ := by
  unfold rounded_ssa.rounded_ssa_ad adGraphRef
  apply WP.spec_bind (guarded_forward_policy x c)
  intro o ho
  rw [← ho]
  cases o with
  | none => exact (WP.spec_ok _).mpr rfl
  | some z =>
    rcases z with ⟨trace,edges⟩
    dsimp only
    apply WP.spec_bind (initial_adj_contract (alloc.vec.Vec.len trace))
    intro adj hinit
    have ha := hinit.1
    change adj.val=initialAdjListRef trace.val.length at ha
    apply WP.spec_bind (reverse_policy (Slice.len x) (alloc.vec.Vec.deref edges) adj)
    intro r hr
    have hr' : r.map (fun v => v.val) = reverseGraphRef x.length edges.val adj.val := by
      simpa [alloc.vec.Vec.deref,Slice.from_val] using hr
    rw [ha] at hr'
    simp only [Option.map_some,Option.bind_some]
    rw [← hr']
    cases r with
    | none => exact (WP.spec_ok _).mpr rfl
    | some out => exact (WP.spec_ok _).mpr rfl

end AxiomADBatch.ScalarIntegration04
