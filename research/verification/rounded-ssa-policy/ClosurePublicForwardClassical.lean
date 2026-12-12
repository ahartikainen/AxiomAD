import NativeRoundedClassical
import IntegrationPublicForwardPolicy

/-! Scoped rounded SSA closure candidate. No automatic L4 promotion. -/
namespace AxiomADBatch.ScalarIntegration05
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open AxiomADBatch.ScalarIntegration04
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open NativeRoundedClassical NativeRoundedClassicalLocal NativeRoundedClassicalForward NativeRoundedClassicalReverse
open Filter
open scoped Topology

theorem public_forward_classical_exact (x : Inputs) (c : Code) :
    rounded_ssa.rounded_ssa_forward x c ⦃ r => r.map (fun v => v.val) = (forwardGraphRef x c).map Prod.fst ∧
      success r (fun t =>
      0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
      t.length=x.length+c.length ∧
      (∀ᶠ s in 𝓝 (0:ℝ), curveOK (inputCurve x) x.length c c.length s) ∧
      ∀ (i : Nat) (hi : i < t.val.length), DifferentiableAt ℝ (primalCurves x c i) 0 ∧
        pairCertified t.val[i] (jet (primalCurves x c i) 0)) ⦄ := by
  exact WP.spec_and (public_forward_policy x c) (NativeRoundedClassical.public_forward_classical x c)

end AxiomADBatch.ScalarIntegration05
