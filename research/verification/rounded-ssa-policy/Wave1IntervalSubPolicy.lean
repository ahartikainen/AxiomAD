import NativeRoundedReverse
import Wave1BoundsPolicy
import Wave1WordSubPolicy

/-! 151-native-admission: interval-sub-policy. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def interval_sub (a b : rounded_ssa.BoundedWord) : Option rounded_ssa.BoundedWord := do
  let e ← ref_sub a.estimate b.estimate
  let l ← ref_sub a.lower b.upper
  let u ← ref_sub a.upper b.lower
  boundsRef e l u

theorem interval_sub_policy (a b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.sub a b ⦃ r => r = interval_sub a b ⦄ := by
  unfold rounded_ssa.BoundedWord.sub interval_sub
  apply WP.spec_bind (word_sub_policy a.estimate b.estimate)
  intro r0 h0
  rw [← h0]
  cases r0 with
  | none => simp [WP.spec_ok]
  | some w0 =>
    apply WP.spec_bind (word_sub_policy a.lower b.upper)
    intro r1 h1
    rw [← h1]
    cases r1 with
    | none => simp [WP.spec_ok]
    | some w1 =>
      apply WP.spec_bind (word_sub_policy a.upper b.lower)
      intro r2 h2
      rw [← h2]
      cases r2 with
      | none => simp [WP.spec_ok]
      | some w2 =>
        exact bounds_policy w0 w1 w2

end AxiomADBatch.L4Wave1
