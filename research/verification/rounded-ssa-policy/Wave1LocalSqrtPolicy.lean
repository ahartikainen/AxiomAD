import Bank4OptionResultBindEq
import NativeRoundedReverse
import Wave1GetPolicy
import Wave1ConstantPolicy
import Wave1IntervalSqrtPolicy
import Wave1IntervalDivPolicy
import Wave1IntervalMulPolicy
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

noncomputable def local_sqrt (tr : Slice Pair) (i : Usize) : Option rounded_ssa.Local := do
  let a ← getRef tr i
  let q ← interval_sqrt a.1
  let g ← interval_div halfRef q
  let dq ← interval_mul g a.2
  let v ← interval_mul g dq
  let dg0 ← interval_div v q
  some (unaryRef i (q,dq) (g,interval_neg dg0))

theorem local_sqrt_policy (tr : Slice Pair) (i : Usize) : rounded_ssa.local tr (exact_ssa_extended.Instruction.Sqrt i) ⦃ out => out = local_sqrt tr i ⦄ := by
  unfold rounded_ssa.local local_sqrt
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
    apply WP.spec_bind (interval_sqrt_policy av)
    intro opt_q h_q
    subst opt_q
    cases eq_q : interval_sqrt av with
    | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
    | some q =>
      try dsimp only
      apply WP.spec_bind (interval_div_policy (literal rounded_ssa.HALF) q)
      intro opt_g h_g
      subst opt_g
      cases eq_g : interval_div (literal rounded_ssa.HALF) q with
      | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
      | some g =>
        try dsimp only
        apply WP.spec_bind (interval_mul_policy g ad)
        intro opt_dq h_dq
        subst opt_dq
        cases eq_dq : interval_mul g ad with
        | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g, eq_dq, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
        | some dq =>
          try dsimp only
          apply WP.spec_bind (interval_mul_policy g dq)
          intro opt_v h_v
          subst opt_v
          cases eq_v : interval_mul g dq with
          | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g, eq_dq, eq_v, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
          | some v =>
            try dsimp only
            apply WP.spec_bind (interval_div_policy v q)
            intro opt_dg0 h_dg0
            subst opt_dg0
            cases eq_dg0 : interval_div v q with
            | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g, eq_dq, eq_v, eq_dg0, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
            | some dg0 =>
              apply WP.spec_bind (interval_neg_policy dg0)
              intro dg hdg
              subst dg
              try unfold rounded_ssa.unary
              try unfold unaryRef
              try dsimp only
              exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g, eq_dq, eq_v, eq_dg0, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])

end AxiomADBatch.L4Wave1
