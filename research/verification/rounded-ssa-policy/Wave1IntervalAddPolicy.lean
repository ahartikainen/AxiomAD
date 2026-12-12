import NativeRoundedReverse
import Wave1BoundsPolicy
import Wave1WordAddPolicy

/-! 151-native-admission: interval-add-policy. Exploratory statement; not a native L4 certificate. -/
namespace AxiomADBatch.L4Wave1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
open AxiomADResearch
open Aeneas Aeneas.Std Result native_guards
open NativeBinary64Cells NativeBinary64Rounding NativeRoundedArithmeticProof NativeWideRoundedProof
open NativeRoundedEndpointProof NativeRoundedAddSub NativeRoundedMul NativeRoundedDiv NativeRoundedFmaSqrt
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

noncomputable def interval_add (a b : rounded_ssa.BoundedWord) : Option rounded_ssa.BoundedWord := do
  let e ← ref_add a.estimate b.estimate
  let l ← ref_add a.lower b.lower
  let u ← ref_add a.upper b.upper
  boundsRef e l u

theorem interval_add_policy (a b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.add a b ⦃ r => r = interval_add a b ⦄ := by
  unfold rounded_ssa.BoundedWord.add interval_add
  apply WP.spec_bind (word_add_policy a.estimate b.estimate)
  intro r0 h0
  rw [← h0]
  cases r0 with
  | none => simp [WP.spec_ok]
  | some w0 =>
    apply WP.spec_bind (word_add_policy a.lower b.lower)
    intro r1 h1
    rw [← h1]
    cases r1 with
    | none => simp [WP.spec_ok]
    | some w1 =>
      apply WP.spec_bind (word_add_policy a.upper b.upper)
      intro r2 h2
      rw [← h2]
      cases r2 with
      | none => simp [WP.spec_ok]
      | some w2 =>
        exact bounds_policy w0 w1 w2

end AxiomADBatch.L4Wave1
