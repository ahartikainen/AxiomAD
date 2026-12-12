import NativeRoundedReverse
import Wave1IntervalAddPolicy

/-! 151-native-admission: pair-add-policy. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def pairAddRef (a b : Pair) : Option Pair := do
  let v ← interval_add a.1 b.1
  let d ← interval_add a.2 b.2
  some (v,d)

theorem pair_add_policy (a b : Pair) : rounded_ssa.pair_add a b ⦃ r => r = pairAddRef a b ⦄ := by
  rcases a with ⟨av,ad⟩
  rcases b with ⟨bv,bd⟩
  unfold rounded_ssa.pair_add pairAddRef
  try dsimp only
  apply WP.spec_bind (interval_add_policy av bv)
  intro r0 h0
  rw [← h0]
  cases r0 with
  | none => simp [WP.spec_ok]
  | some v =>
    try dsimp only
    apply WP.spec_bind (interval_add_policy ad bd)
    intro r1 h1
    rw [← h1]
    cases r1 with
    | none => simp [WP.spec_ok]
    | some d =>
      try dsimp only
      simp [WP.spec_ok]

end AxiomADBatch.L4Wave1
