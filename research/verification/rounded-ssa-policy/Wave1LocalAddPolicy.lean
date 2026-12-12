import Bank4OptionResultBindEq
import NativeRoundedReverse
import Wave1GetPolicy
import Wave1ConstantPolicy
import Wave1PairAddPolicy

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

noncomputable def local_add (tr : Slice Pair) (l r : Usize) : Option rounded_ssa.Local := do
  let a ← getRef tr l
  let b ← getRef tr r
  let p ← pairAddRef a b
  some (binaryRef l r p (oneRef,zeroRef) (oneRef,zeroRef))

theorem local_add_policy (tr : Slice Pair) (l r : Usize) : rounded_ssa.local tr (exact_ssa_extended.Instruction.Add l r) ⦃ out => out = local_add tr l r ⦄ := by
  unfold rounded_ssa.local local_add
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
    try dsimp only
    apply WP.spec_bind (get_policy tr r)
    intro opt_b h_b
    subst opt_b
    cases eq_b : getRef tr r with
    | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
    | some b =>
      try dsimp only
      apply WP.spec_bind (pair_add_policy a b)
      intro opt_p h_p
      subst opt_p
      cases eq_p : pairAddRef a b with
      | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_p, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
      | some p =>
        try unfold rounded_ssa.binary
        try unfold binaryRef
        try dsimp only
        exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_p, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])

end AxiomADBatch.L4Wave1
