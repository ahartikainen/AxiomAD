import NativeRoundedReverse
import IntegrationPublicADPolicy

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration04
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- The public AD call has an exact rounded result (or rejection), and each
    successful result encloses the same independent real forward and reverse
    recurrences. No caller-supplied numerical trace or admission premise. -/
theorem public_ad_contract (x : Inputs) (c : Code) : rounded_ssa.rounded_ssa_ad x c ⦃ r =>
    r.map (fun v => (v.1.val,v.2.val)) = adGraphRef x c ∧
    success r (fun v =>
      0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
      v.1.length=x.length+c.length ∧ v.2.length=x.length+c.length ∧
      visited x c c.length ∧ listMatches pairMatches v.1.val (forwardRef x c c.length).1 ∧
      listMatches pairMatches v.2.val (reversePrefix x.length c.length (forwardRef x c c.length).2
        (initialRef (x.length+c.length)) c.length)) ⦄ := by
  exact WP.spec_and (public_ad_policy x c) (public_ad x c)

end AxiomADBatch.ScalarIntegration04
