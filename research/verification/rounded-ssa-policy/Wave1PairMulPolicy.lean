import Bank4OptionResultBindEq
import NativeRoundedReverse
import Wave1IntervalMulPolicy
import Wave1IntervalAddPolicy

/-! 151-native-admission: pair-mul-policy. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def pairMulRef (a b : Pair) : Option Pair := do
  let v ← interval_mul a.1 b.1
  let da ← interval_mul a.2 b.1
  let db ← interval_mul a.1 b.2
  let d ← interval_add da db
  some (v,d)

theorem pair_mul_policy (a b : Pair) : rounded_ssa.pair_mul a b ⦃ r => r = pairMulRef a b ⦄ := by
  rcases a with ⟨av,ad⟩
  rcases b with ⟨bv,bd⟩
  unfold rounded_ssa.pair_mul pairMulRef
  try dsimp only
  apply WP.spec_bind (interval_mul_policy av bv)
  intro opt_v h_v
  subst opt_v
  cases eq_v : interval_mul av bv with
  | none => exact (WP.spec_ok _).mpr (by simp [eq_v, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd])
  | some v =>
    try dsimp only
    apply WP.spec_bind (interval_mul_policy ad bv)
    intro opt_da h_da
    subst opt_da
    cases eq_da : interval_mul ad bv with
    | none => exact (WP.spec_ok _).mpr (by simp [eq_v, eq_da, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd])
    | some da =>
      try dsimp only
      apply WP.spec_bind (interval_mul_policy av bd)
      intro opt_db h_db
      subst opt_db
      cases eq_db : interval_mul av bd with
      | none => exact (WP.spec_ok _).mpr (by simp [eq_v, eq_da, eq_db, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd])
      | some db =>
        try dsimp only
        apply WP.spec_bind (interval_add_policy da db)
        intro opt_d h_d
        subst opt_d
        cases eq_d : interval_add da db with
        | none => exact (WP.spec_ok _).mpr (by simp [eq_v, eq_da, eq_db, eq_d, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd])
        | some d =>
          exact (WP.spec_ok _).mpr (by simp [eq_v, eq_da, eq_db, eq_d, Option.bind_some, Option.bind_none, Prod.fst, Prod.snd])

end AxiomADBatch.L4Wave1
