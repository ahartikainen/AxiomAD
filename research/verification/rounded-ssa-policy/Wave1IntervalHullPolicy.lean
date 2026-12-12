import NativeRoundedReverse
import Wave1EndpointPolicy
import Wave1BoundsPolicy
import Wave1MinWordPolicy
import Wave1MaxWordPolicy

/-! 151-native-admission: Complete ordered corner selection, overflow gate and padding for the actual extracted hull.. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def interval_hull (a b : rounded_ssa.BoundedWord) (divide : Bool) : Option rounded_ssa.BoundedWord := do
  let e ← endpointRef a.estimate b.estimate divide
  let w0 ← endpointRef a.lower b.lower divide
  let w1 ← endpointRef a.lower b.upper divide
  let w2 ← endpointRef a.upper b.lower divide
  let w3 ← endpointRef a.upper b.upper divide
  let min_w0_w1 := minRef w0 w1
  let min_w2_w3 := minRef w2 w3
  let min_w0_w3 := minRef min_w0_w1 min_w2_w3
  let max_w0_w1 := maxRef w0 w1
  let max_w2_w3 := maxRef w2 w3
  let max_w0_w3 := maxRef max_w0_w1 max_w2_w3
  boundsRef e min_w0_w3 max_w0_w3

theorem interval_hull_policy (a b : rounded_ssa.BoundedWord) (divide : Bool) : rounded_ssa.BoundedWord.binary_hull a b divide ⦃ r => r = interval_hull a b divide ⦄ := by
  unfold rounded_ssa.BoundedWord.binary_hull interval_hull
  try dsimp only
  apply WP.spec_bind (endpoint_policy a.estimate b.estimate divide)
  intro r0 h0
  rw [← h0]
  cases r0 with
  | none => simp [WP.spec_ok]
  | some e =>
    try dsimp only
    apply WP.spec_bind (endpoint_policy a.lower b.lower divide)
    intro r1 h1
    rw [← h1]
    cases r1 with
    | none => simp [WP.spec_ok]
    | some w0 =>
      try dsimp only
      apply WP.spec_bind (endpoint_policy a.lower b.upper divide)
      intro r2 h2
      rw [← h2]
      cases r2 with
      | none => simp [WP.spec_ok]
      | some w1 =>
        try dsimp only
        apply WP.spec_bind (endpoint_policy a.upper b.lower divide)
        intro r3 h3
        rw [← h3]
        cases r3 with
        | none => simp [WP.spec_ok]
        | some w2 =>
          try dsimp only
          apply WP.spec_bind (endpoint_policy a.upper b.upper divide)
          intro r4 h4
          rw [← h4]
          cases r4 with
          | none => simp [WP.spec_ok]
          | some w3 =>
            try dsimp only
            apply WP.spec_bind (min_word_policy w0 w1)
            intro z hz
            subst z
            try dsimp only
            apply WP.spec_bind (min_word_policy w2 w3)
            intro z hz
            subst z
            try dsimp only
            apply WP.spec_bind (min_word_policy (minRef w0 w1) (minRef w2 w3))
            intro z hz
            subst z
            try dsimp only
            apply WP.spec_bind (max_word_policy w0 w1)
            intro z hz
            subst z
            try dsimp only
            apply WP.spec_bind (max_word_policy w2 w3)
            intro z hz
            subst z
            try dsimp only
            apply WP.spec_bind (max_word_policy (maxRef w0 w1) (maxRef w2 w3))
            intro z hz
            subst z
            try dsimp only
            exact bounds_policy e (minRef (minRef w0 w1) (minRef w2 w3)) (maxRef (maxRef w0 w1) (maxRef w2 w3))

end AxiomADBatch.L4Wave1
