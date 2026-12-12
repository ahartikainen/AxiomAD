import NativeRoundedReverse
import Wave1FmaEndpointPolicy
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

noncomputable def interval_fma (a b c : rounded_ssa.BoundedWord) : Option rounded_ssa.BoundedWord := do
  let e ← fmaEndpointRef a.estimate b.estimate c.estimate
  let w0 ← fmaEndpointRef a.lower b.lower c.lower
  let w1 ← fmaEndpointRef a.lower b.lower c.upper
  let w2 ← fmaEndpointRef a.lower b.upper c.lower
  let w3 ← fmaEndpointRef a.lower b.upper c.upper
  let w4 ← fmaEndpointRef a.upper b.lower c.lower
  let w5 ← fmaEndpointRef a.upper b.lower c.upper
  let w6 ← fmaEndpointRef a.upper b.upper c.lower
  let w7 ← fmaEndpointRef a.upper b.upper c.upper
  let min_w0_w1 := minRef w0 w1
  let min_w2_w3 := minRef w2 w3
  let min_w0_w3 := minRef min_w0_w1 min_w2_w3
  let min_w4_w5 := minRef w4 w5
  let min_w6_w7 := minRef w6 w7
  let min_w4_w7 := minRef min_w4_w5 min_w6_w7
  let min_w0_w7 := minRef min_w0_w3 min_w4_w7
  let max_w0_w1 := maxRef w0 w1
  let max_w2_w3 := maxRef w2 w3
  let max_w0_w3 := maxRef max_w0_w1 max_w2_w3
  let max_w4_w5 := maxRef w4 w5
  let max_w6_w7 := maxRef w6 w7
  let max_w4_w7 := maxRef max_w4_w5 max_w6_w7
  let max_w0_w7 := maxRef max_w0_w3 max_w4_w7
  boundsRef e min_w0_w7 max_w0_w7

theorem interval_fma_policy (a b c : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.fma a b c ⦃ r => r = interval_fma a b c ⦄ := by
  unfold rounded_ssa.BoundedWord.fma interval_fma
  try dsimp only
  apply WP.spec_bind (fma_endpoint_policy a.estimate b.estimate c.estimate)
  intro r0 h0
  rw [← h0]
  cases r0 with
  | none => simp [WP.spec_ok]
  | some e =>
    try dsimp only
    apply WP.spec_bind (fma_endpoint_policy a.lower b.lower c.lower)
    intro r1 h1
    rw [← h1]
    cases r1 with
    | none => simp [WP.spec_ok]
    | some w0 =>
      try dsimp only
      apply WP.spec_bind (fma_endpoint_policy a.lower b.lower c.upper)
      intro r2 h2
      rw [← h2]
      cases r2 with
      | none => simp [WP.spec_ok]
      | some w1 =>
        try dsimp only
        apply WP.spec_bind (fma_endpoint_policy a.lower b.upper c.lower)
        intro r3 h3
        rw [← h3]
        cases r3 with
        | none => simp [WP.spec_ok]
        | some w2 =>
          try dsimp only
          apply WP.spec_bind (fma_endpoint_policy a.lower b.upper c.upper)
          intro r4 h4
          rw [← h4]
          cases r4 with
          | none => simp [WP.spec_ok]
          | some w3 =>
            try dsimp only
            apply WP.spec_bind (fma_endpoint_policy a.upper b.lower c.lower)
            intro r5 h5
            rw [← h5]
            cases r5 with
            | none => simp [WP.spec_ok]
            | some w4 =>
              try dsimp only
              apply WP.spec_bind (fma_endpoint_policy a.upper b.lower c.upper)
              intro r6 h6
              rw [← h6]
              cases r6 with
              | none => simp [WP.spec_ok]
              | some w5 =>
                try dsimp only
                apply WP.spec_bind (fma_endpoint_policy a.upper b.upper c.lower)
                intro r7 h7
                rw [← h7]
                cases r7 with
                | none => simp [WP.spec_ok]
                | some w6 =>
                  try dsimp only
                  apply WP.spec_bind (fma_endpoint_policy a.upper b.upper c.upper)
                  intro r8 h8
                  rw [← h8]
                  cases r8 with
                  | none => simp [WP.spec_ok]
                  | some w7 =>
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
                    apply WP.spec_bind (min_word_policy w4 w5)
                    intro z hz
                    subst z
                    try dsimp only
                    apply WP.spec_bind (min_word_policy w6 w7)
                    intro z hz
                    subst z
                    try dsimp only
                    apply WP.spec_bind (min_word_policy (minRef w4 w5) (minRef w6 w7))
                    intro z hz
                    subst z
                    try dsimp only
                    apply WP.spec_bind (min_word_policy (minRef (minRef w0 w1) (minRef w2 w3)) (minRef (minRef w4 w5) (minRef w6 w7)))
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
                    apply WP.spec_bind (max_word_policy w4 w5)
                    intro z hz
                    subst z
                    try dsimp only
                    apply WP.spec_bind (max_word_policy w6 w7)
                    intro z hz
                    subst z
                    try dsimp only
                    apply WP.spec_bind (max_word_policy (maxRef w4 w5) (maxRef w6 w7))
                    intro z hz
                    subst z
                    try dsimp only
                    apply WP.spec_bind (max_word_policy (maxRef (maxRef w0 w1) (maxRef w2 w3)) (maxRef (maxRef w4 w5) (maxRef w6 w7)))
                    intro z hz
                    subst z
                    try dsimp only
                    exact bounds_policy e (minRef (minRef (minRef w0 w1) (minRef w2 w3)) (minRef (minRef w4 w5) (minRef w6 w7))) (maxRef (maxRef (maxRef w0 w1) (maxRef w2 w3)) (maxRef (maxRef w4 w5) (maxRef w6 w7)))

end AxiomADBatch.L4Wave1
