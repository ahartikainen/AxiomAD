import Bank4OptionResultBindEq
import NativeRoundedReverse
import Wave1GetPolicy
import Wave1ConstantPolicy
import Wave1IntervalFmaPolicy
import Wave1IntervalAddPolicy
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

noncomputable def local_fma (tr : Slice Pair) (l r t : Usize) : Option rounded_ssa.Local := do
  let a ← getRef tr l
  let b ← getRef tr r
  let c ← getRef tr t
  let v ← interval_fma a.1 b.1 c.1
  let d1 ← interval_mul a.2 b.1
  let d2 ← interval_mul a.1 b.2
  let d3 ← interval_add d1 d2
  let d ← interval_add d3 c.2
  some ({pair := (v,d), edges := {first := {target:=l,coefficient:=b}, second := some {target:=r,coefficient:=a}, third := some {target:=t,coefficient:=(oneRef,zeroRef)}}})

theorem local_fma_policy (tr : Slice Pair) (l r t : Usize) : rounded_ssa.local tr (exact_ssa_extended.Instruction.Fma l r t) ⦃ out => out = local_fma tr l r t ⦄ := by
  unfold rounded_ssa.local local_fma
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
      apply WP.spec_bind (get_policy tr t)
      intro opt_c h_c
      subst opt_c
      cases eq_c : getRef tr t with
      | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_c, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
      | some c =>
        rcases c with ⟨cv,cd⟩
        try dsimp only
        apply WP.spec_bind (interval_fma_policy av bv cv)
        intro opt_v h_v
        subst opt_v
        cases eq_v : interval_fma av bv cv with
        | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_c, eq_v, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
        | some v =>
          try dsimp only
          apply WP.spec_bind (interval_mul_policy ad bv)
          intro opt_d1 h_d1
          subst opt_d1
          cases eq_d1 : interval_mul ad bv with
          | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_c, eq_v, eq_d1, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
          | some d1 =>
            try dsimp only
            apply WP.spec_bind (interval_mul_policy av bd)
            intro opt_d2 h_d2
            subst opt_d2
            cases eq_d2 : interval_mul av bd with
            | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_c, eq_v, eq_d1, eq_d2, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
            | some d2 =>
              try dsimp only
              apply WP.spec_bind (interval_add_policy d1 d2)
              intro opt_d3 h_d3
              subst opt_d3
              cases eq_d3 : interval_add d1 d2 with
              | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_c, eq_v, eq_d1, eq_d2, eq_d3, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
              | some d3 =>
                try dsimp only
                apply WP.spec_bind (interval_add_policy d3 cd)
                intro opt_d h_d
                subst opt_d
                cases eq_d : interval_add d3 cd with
                | none => exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_c, eq_v, eq_d1, eq_d2, eq_d3, eq_d, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])
                | some d =>
                  try dsimp only
                  exact (WP.spec_ok _).mpr (by simp [eq_a, eq_b, eq_c, eq_v, eq_d1, eq_d2, eq_d3, eq_d, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef])

end AxiomADBatch.L4Wave1
