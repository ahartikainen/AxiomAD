import NativeRoundedClassical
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

open NativeRoundedClassical NativeRoundedClassicalLocal NativeRoundedClassicalForward NativeRoundedClassicalReverse
open Filter
open scoped Topology

theorem public_ad_classical_exact (x : Inputs) (c : Code) :
    rounded_ssa.rounded_ssa_ad x c ⦃ r => r.map (fun v => (v.1.val,v.2.val)) = adGraphRef x c ∧
      success r (fun v =>
      0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
      v.1.length=x.length+c.length ∧ v.2.length=x.length+c.length ∧
      (∀ᶠ s in 𝓝 (0:ℝ), curveOK (inputCurve x) x.length c c.length s) ∧
      (∀ (i : Nat) (hi : i < v.1.val.length), DifferentiableAt ℝ (primalCurves x c i) 0 ∧
        pairCertified v.1.val[i] (jet (primalCurves x c i) 0)) ∧
      (∀ (i : Nat) (hi : i < v.2.val.length), pairCertified v.2.val[i]
        (reversePrefix x.length c.length (forwardRef x c c.length).2
          (initialRef (x.length+c.length)) c.length i)) ∧
      (∀ (i : Nat) (hi : i < v.2.val.length), i < x.length → DifferentiableAt ℝ (partialCurve x c i) 0 ∧
        pairCertified v.2.val[i] (jet (partialCurve x c i) 0))) ⦄ := by
  exact WP.spec_and (public_ad_policy x c) (NativeRoundedClassical.public_ad_classical x c)

end AxiomADBatch.ScalarIntegration05
