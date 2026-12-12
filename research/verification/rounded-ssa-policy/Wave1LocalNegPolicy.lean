import NativeRoundedReverse
import Wave1GetPolicy
import Wave1ConstantPolicy
import Wave1IntervalNegPolicy

/-! 151-native-admission: Exact ordered local jet admission and output; no successful-only premise.. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def local_neg (tr : Slice Pair) (i : Usize) : Option rounded_ssa.Local := do
  let a ← getRef tr i
  some (unaryRef i (interval_neg a.1,interval_neg a.2) (interval_neg oneRef,zeroRef))

theorem local_neg_policy (tr : Slice Pair) (i : Usize) : rounded_ssa.local tr (exact_ssa_extended.Instruction.Neg i) ⦃ out => out = local_neg tr i ⦄ := by
  unfold rounded_ssa.local local_neg
  apply WP.spec_bind (constant_policy rounded_ssa.ONE)
  intro one hone
  subst one
  apply WP.spec_bind (constant_policy rounded_ssa.TWO)
  intro two htwo
  subst two
  apply WP.spec_bind (constant_policy rounded_ssa.HALF)
  intro half hhalf
  subst half
  apply WP.spec_bind (constant_policy 0#u64)
  intro zero hzero
  subst zero
  try simp only [oneRef, twoRef, halfRef, zeroRef]
  try dsimp only
  apply WP.spec_bind (get_policy tr i)
  intro opt_a h_a
  try simp only [Option.bind_some]
  rw [← h_a]
  cases opt_a with
  | none => simp [WP.spec_ok]
  | some a =>
    rcases a with ⟨av,ad⟩
    try dsimp only
    apply WP.spec_bind (interval_neg_policy av)
    intro v hv
    subst v
    try dsimp only
    apply WP.spec_bind (interval_neg_policy ad)
    intro d hd
    subst d
    try dsimp only
    apply WP.spec_bind (interval_neg_policy (literal rounded_ssa.ONE))
    intro minus hminus
    subst minus
    try simp only [Option.bind_some]
    try dsimp only
    unfold rounded_ssa.unary unaryRef
    apply (WP.spec_ok _).mpr
    rfl

end AxiomADBatch.L4Wave1
