import NativeRoundedReverse
import Wave1IntervalHullPolicy
import Wave1DivisionZeroPolicy

/-! 151-native-admission: interval-div-policy. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def interval_div (a b : rounded_ssa.BoundedWord) :=
  if RoundedWordOrder.rank b.lower.bv ≤ 0 ∧ 0 ≤ RoundedWordOrder.rank b.upper.bv then none else interval_hull a b true

theorem interval_div_policy (a b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.div a b ⦃ r => r = interval_div a b ⦄ := by
  unfold rounded_ssa.BoundedWord.div interval_div
  apply WP.spec_bind (division_zero_policy b)
  intro r hr
  cases r with
  | false =>
    have h : ¬ (RoundedWordOrder.rank b.lower.bv ≤ 0 ∧ 0 ≤ RoundedWordOrder.rank b.upper.bv) := by simpa using hr
    simp only [h,ite_false,Bool.false_eq_true]
    exact interval_hull_policy a b true
  | true =>
    have h : RoundedWordOrder.rank b.lower.bv ≤ 0 ∧ 0 ≤ RoundedWordOrder.rank b.upper.bv := hr.mp rfl
    simp [h,WP.spec_ok]

end AxiomADBatch.L4Wave1
