import Bank4OptionResultBindEq
import NativeRoundedReverse
import Wave1GetPolicy
import Wave1ConstantPolicy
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

noncomputable def local_reciprocal (tr : Slice Pair) (i : Usize) : Option rounded_ssa.Local := do
  let a ← getRef tr i
  let q ← interval_div oneRef a.1
  let g0 ← interval_mul q q
  let q2 ← interval_mul twoRef q
  let q3 ← interval_mul q2 q
  let q4 ← interval_mul q3 q
  let dg ← interval_mul q4 a.2
  let d ← interval_mul (interval_neg g0) a.2
  some (unaryRef i (q,d) (interval_neg g0,dg))

theorem local_reciprocal_policy (tr : Slice Pair) (i : Usize) : rounded_ssa.local tr (exact_ssa_extended.Instruction.Reciprocal i) ⦃ out => out = local_reciprocal tr i ⦄ := by
  unfold rounded_ssa.local local_reciprocal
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
    apply WP.spec_bind (interval_div_policy (literal rounded_ssa.ONE) av)
    intro opt_q h_q
    subst opt_q
    cases eq_q : interval_div (literal rounded_ssa.ONE) av with
    | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
    | some q =>
      try dsimp only
      apply WP.spec_bind (interval_mul_policy q q)
      intro opt_g0 h_g0
      subst opt_g0
      cases eq_g0 : interval_mul q q with
      | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g0, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
      | some g0 =>
        apply WP.spec_bind (interval_neg_policy g0)
        intro g hg
        subst g
        try dsimp only
        apply WP.spec_bind (interval_mul_policy (literal rounded_ssa.TWO) q)
        intro opt_q2 h_q2
        subst opt_q2
        cases eq_q2 : interval_mul (literal rounded_ssa.TWO) q with
        | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g0, eq_q2, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
        | some q2 =>
          try dsimp only
          apply WP.spec_bind (interval_mul_policy q2 q)
          intro opt_q3 h_q3
          subst opt_q3
          cases eq_q3 : interval_mul q2 q with
          | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g0, eq_q2, eq_q3, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
          | some q3 =>
            try dsimp only
            apply WP.spec_bind (interval_mul_policy q3 q)
            intro opt_q4 h_q4
            subst opt_q4
            cases eq_q4 : interval_mul q3 q with
            | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g0, eq_q2, eq_q3, eq_q4, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
            | some q4 =>
              try dsimp only
              apply WP.spec_bind (interval_mul_policy q4 ad)
              intro opt_dg h_dg
              subst opt_dg
              cases eq_dg : interval_mul q4 ad with
              | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g0, eq_q2, eq_q3, eq_q4, eq_dg, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
              | some dg =>
                try dsimp only
                apply WP.spec_bind (interval_mul_policy (interval_neg g0) ad)
                intro opt_d h_d
                subst opt_d
                cases eq_d : interval_mul (interval_neg g0) ad with
                | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g0, eq_q2, eq_q3, eq_q4, eq_dg, eq_d, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
                | some d =>
                  try unfold rounded_ssa.unary
                  try unfold unaryRef
                  try dsimp only
                  exact (WP.spec_ok _).mpr (by simp [eq_a, eq_q, eq_g0, eq_q2, eq_q3, eq_q4, eq_dg, eq_d, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])

end AxiomADBatch.L4Wave1
