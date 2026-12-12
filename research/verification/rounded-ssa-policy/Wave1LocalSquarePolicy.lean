import Bank4OptionResultBindEq
import NativeRoundedReverse
import Wave1GetPolicy
import Wave1ConstantPolicy
import Wave1IntervalMulPolicy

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

noncomputable def local_square (tr : Slice Pair) (i : Usize) : Option rounded_ssa.Local := do
  let a ← getRef tr i
  let g ← interval_mul twoRef a.1
  let v ← interval_mul a.1 a.1
  let d ← interval_mul g a.2
  let dg ← interval_mul twoRef a.2
  some (unaryRef i (v,d) (g,dg))

theorem local_square_policy (tr : Slice Pair) (i : Usize) : rounded_ssa.local tr (exact_ssa_extended.Instruction.Square i) ⦃ out => out = local_square tr i ⦄ := by
  unfold rounded_ssa.local local_square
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
  subst opt_a
  cases eq_a : getRef tr i with
  | none => exact (WP.spec_ok _).mpr (by simp [eq_a, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
  | some a =>
    rcases a with ⟨av,ad⟩
    try dsimp only
    apply WP.spec_bind (interval_mul_policy (literal rounded_ssa.TWO) av)
    intro opt_g h_g
    subst opt_g
    cases eq_g : interval_mul (literal rounded_ssa.TWO) av with
    | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_g, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
    | some g =>
      try dsimp only
      apply WP.spec_bind (interval_mul_policy av av)
      intro opt_v h_v
      subst opt_v
      cases eq_v : interval_mul av av with
      | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_g, eq_v, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
      | some v =>
        try dsimp only
        apply WP.spec_bind (interval_mul_policy g ad)
        intro opt_d h_d
        subst opt_d
        cases eq_d : interval_mul g ad with
        | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_g, eq_v, eq_d, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
        | some d =>
          try dsimp only
          apply WP.spec_bind (interval_mul_policy (literal rounded_ssa.TWO) ad)
          intro opt_dg h_dg
          subst opt_dg
          cases eq_dg : interval_mul (literal rounded_ssa.TWO) ad with
          | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_g, eq_v, eq_d, eq_dg, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
          | some dg =>
            try unfold rounded_ssa.unary
            try unfold unaryRef
            try dsimp only
            exact (WP.spec_ok _).mpr (by simp [eq_a, eq_g, eq_v, eq_d, eq_dg, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])

end AxiomADBatch.L4Wave1
