import NativeRoundedReverse
import Wave1BoundsPolicy
import Wave1WordSqrtPolicy
import Wave1SqrtDomainPolicy

/-! 151-native-admission: interval-sqrt-policy. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def interval_sqrt (a : rounded_ssa.BoundedWord) : Option rounded_ssa.BoundedWord :=
  if 0 < RoundedWordOrder.rank a.lower.bv then do
    let e ← ref_sqrt a.estimate
    let l ← ref_sqrt a.lower
    let u ← ref_sqrt a.upper
    boundsRef e l u
  else none

theorem interval_sqrt_policy (a : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.sqrt a ⦃ r => r = interval_sqrt a ⦄ := by
  unfold rounded_ssa.BoundedWord.sqrt interval_sqrt
  apply WP.spec_bind (sqrt_domain_policy a)
  intro r hr
  cases r with
  | false =>
    have h : ¬ 0 < RoundedWordOrder.rank a.lower.bv := by simpa using hr
    simp [h,WP.spec_ok]
  | true =>
    have h : 0 < RoundedWordOrder.rank a.lower.bv := hr.mp rfl
    simp only [h,ite_true]
    try dsimp only
    apply WP.spec_bind (word_sqrt_policy a.estimate)
    intro r0 h0
    rw [← h0]
    cases r0 with
    | none => simp [WP.spec_ok]
    | some e =>
      try dsimp only
      apply WP.spec_bind (word_sqrt_policy a.lower)
      intro r1 h1
      rw [← h1]
      cases r1 with
      | none => simp [WP.spec_ok]
      | some l =>
        try dsimp only
        apply WP.spec_bind (word_sqrt_policy a.upper)
        intro r2 h2
        rw [← h2]
        cases r2 with
        | none => simp [WP.spec_ok]
        | some u =>
          try dsimp only
          exact bounds_policy e l u

end AxiomADBatch.L4Wave1
