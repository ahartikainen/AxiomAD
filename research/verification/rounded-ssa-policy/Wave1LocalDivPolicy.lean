import Bank4OptionResultBindEq
import NativeRoundedReverse
import Wave1GetPolicy
import Wave1ConstantPolicy
import Wave1IntervalDivPolicy
import Wave1IntervalMulPolicy
import Wave1IntervalNegPolicy
import Wave1IntervalAddPolicy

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

noncomputable def local_div (tr : Slice Pair) (l r : Usize) : Option rounded_ssa.Local := do
  let a ← getRef tr l
  let b ← getRef tr r
  let q ← interval_div a.1 b.1
  let ga ← interval_div oneRef b.1
  let g0 ← interval_mul q ga
  let da ← interval_mul ga a.2
  let db ← interval_mul (interval_neg g0) b.2
  let dq ← interval_add da db
  let ga2 ← interval_mul ga ga
  let dga0 ← interval_mul ga2 b.2
  let dgb1 ← interval_mul dq ga
  let dgb2 ← interval_mul q (interval_neg dga0)
  let dgb0 ← interval_add dgb1 dgb2
  some (binaryRef l r (q,dq) (ga,interval_neg dga0) (interval_neg g0,interval_neg dgb0))

theorem local_div_policy (tr : Slice Pair) (l r : Usize) : rounded_ssa.local tr (exact_ssa_extended.Instruction.Div l r) ⦃ out => out = local_div tr l r ⦄ := by
  unfold rounded_ssa.local local_div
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
  | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
  | some a =>
    rcases a with ⟨av,ad⟩
    try dsimp only
    apply WP.spec_bind (get_policy tr r)
    intro opt_b h_b
    subst opt_b
    cases eq_b : getRef tr r with
    | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
    | some b =>
      rcases b with ⟨bv,bd⟩
      try dsimp only
      apply WP.spec_bind (interval_div_policy av bv)
      intro opt_q h_q
      subst opt_q
      cases eq_q : interval_div av bv with
      | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
      | some q =>
        try dsimp only
        apply WP.spec_bind (interval_div_policy (literal rounded_ssa.ONE) bv)
        intro opt_ga h_ga
        subst opt_ga
        cases eq_ga : interval_div (literal rounded_ssa.ONE) bv with
        | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
        | some ga =>
          try dsimp only
          apply WP.spec_bind (interval_mul_policy q ga)
          intro opt_g0 h_g0
          subst opt_g0
          cases eq_g0 : interval_mul q ga with
          | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
          | some g0 =>
            apply WP.spec_bind (interval_neg_policy g0)
            intro gb hgb
            subst gb
            try dsimp only
            apply WP.spec_bind (interval_mul_policy ga ad)
            intro opt_da h_da
            subst opt_da
            cases eq_da : interval_mul ga ad with
            | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, eq_da, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
            | some da =>
              try dsimp only
              apply WP.spec_bind (interval_mul_policy (interval_neg g0) bd)
              intro opt_db h_db
              subst opt_db
              cases eq_db : interval_mul (interval_neg g0) bd with
              | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, eq_da, eq_db, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
              | some db =>
                try dsimp only
                apply WP.spec_bind (interval_add_policy da db)
                intro opt_dq h_dq
                subst opt_dq
                cases eq_dq : interval_add da db with
                | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, eq_da, eq_db, eq_dq, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
                | some dq =>
                  try dsimp only
                  apply WP.spec_bind (interval_mul_policy ga ga)
                  intro opt_ga2 h_ga2
                  subst opt_ga2
                  cases eq_ga2 : interval_mul ga ga with
                  | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, eq_da, eq_db, eq_dq, eq_ga2, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
                  | some ga2 =>
                    try dsimp only
                    apply WP.spec_bind (interval_mul_policy ga2 bd)
                    intro opt_dga0 h_dga0
                    subst opt_dga0
                    cases eq_dga0 : interval_mul ga2 bd with
                    | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, eq_da, eq_db, eq_dq, eq_ga2, eq_dga0, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
                    | some dga0 =>
                      apply WP.spec_bind (interval_neg_policy dga0)
                      intro dga hdga
                      subst dga
                      try dsimp only
                      apply WP.spec_bind (interval_mul_policy dq ga)
                      intro opt_dgb1 h_dgb1
                      subst opt_dgb1
                      cases eq_dgb1 : interval_mul dq ga with
                      | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, eq_da, eq_db, eq_dq, eq_ga2, eq_dga0, eq_dgb1, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
                      | some dgb1 =>
                        try dsimp only
                        apply WP.spec_bind (interval_mul_policy q (interval_neg dga0))
                        intro opt_dgb2 h_dgb2
                        subst opt_dgb2
                        cases eq_dgb2 : interval_mul q (interval_neg dga0) with
                        | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, eq_da, eq_db, eq_dq, eq_ga2, eq_dga0, eq_dgb1, eq_dgb2, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
                        | some dgb2 =>
                          try dsimp only
                          apply WP.spec_bind (interval_add_policy dgb1 dgb2)
                          intro opt_dgb0 h_dgb0
                          subst opt_dgb0
                          cases eq_dgb0 : interval_add dgb1 dgb2 with
                          | none => exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, eq_da, eq_db, eq_dq, eq_ga2, eq_dga0, eq_dgb1, eq_dgb2, eq_dgb0, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])
                          | some dgb0 =>
                            apply WP.spec_bind (interval_neg_policy dgb0)
                            intro dgb hdgb
                            subst dgb
                            try unfold rounded_ssa.binary
                            try unfold binaryRef
                            try dsimp only
                            exact (WP.spec_ok _).mpr (by simp only [eq_a, eq_b, eq_q, eq_ga, eq_g0, eq_da, eq_db, eq_dq, eq_ga2, eq_dga0, eq_dgb1, eq_dgb2, eq_dgb0, Bind.bind, Option.bind, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd, oneRef, twoRef, halfRef, zeroRef, binaryRef, unaryRef, eq_self])

end AxiomADBatch.L4Wave1
