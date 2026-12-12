import Bank4OptionResultBindEq
import NativeRoundedReverse
import Wave1GetPolicy
import Wave1ConstantPolicy
import Wave1IntervalSubPolicy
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

noncomputable def local_sub (tr : Slice Pair) (l r : Usize) : Option rounded_ssa.Local := do
  let a ← getRef tr l
  let b ← getRef tr r
  let v ← interval_sub a.1 b.1
  let d ← interval_sub a.2 b.2
  some (binaryRef l r (v,d) (oneRef,zeroRef) (interval_neg oneRef,zeroRef))

theorem local_sub_policy (tr : Slice Pair) (l r : Usize) : rounded_ssa.local tr (exact_ssa_extended.Instruction.Sub l r) ⦃ out => out = local_sub tr l r ⦄ := by
  unfold rounded_ssa.local local_sub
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
  apply WP.spec_bind (get_policy tr l)
  intro opt_a h_a
  subst opt_a
  cases eq_a : getRef tr l with
  | none => exact (WP.spec_ok _).mpr (by simp [eq_a, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
  | some a =>
    rcases a with ⟨av,ad⟩
    try dsimp only
    apply WP.spec_bind (get_policy tr r)
    intro opt_b h_b
    subst opt_b
    cases eq_b : getRef tr r with
    | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
    | some b =>
      rcases b with ⟨bv,bd⟩
      try dsimp only
      apply WP.spec_bind (interval_sub_policy av bv)
      intro opt_v h_v
      subst opt_v
      cases eq_v : interval_sub av bv with
      | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_v, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
      | some v =>
        try dsimp only
        apply WP.spec_bind (interval_sub_policy ad bd)
        intro opt_d h_d
        subst opt_d
        cases eq_d : interval_sub ad bd with
        | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_v, eq_d, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
        | some d =>
          apply WP.spec_bind (interval_neg_policy (literal rounded_ssa.ONE))
          intro minus hminus
          subst minus
          try unfold rounded_ssa.binary
          try unfold binaryRef
          try dsimp only
          exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_v, eq_d, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])

end AxiomADBatch.L4Wave1
