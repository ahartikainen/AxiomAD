import NativeRoundedReverse
import Wave1FiniteWordPolicy

/-! 151-native-admission: Exact constructor result, including outward-extreme rejection; stronger than successful enclosure alone.. Exploratory statement; not a native L4 certificate. -/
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

open RoundedWordOrder (downIndex upIndex minWord maxWord)
/-- The selected words are reconstructed from the independent raw-word order. -/
def fromWord (w : BitVec 64) : U64 := ⟨w⟩
def fromIndex (n : Nat) : U64 := fromWord (BitVec.ofNat 64 n)
noncomputable def boundsRef (e l u : U64) : Option rounded_ssa.BoundedWord := do
  if ¬ RoundedWordOrder.finite e.bv then none else
    let lo ← (downIndex l.val).map fromIndex
    let hi ← (upIndex u.val).map fromIndex
    some {estimate := e, lower := fromWord (minWord lo.bv e.bv), upper := fromWord (maxWord hi.bv e.bv)}

theorem bounds_policy (e l u : U64) : rounded_ssa.BoundedWord.bounds e l u ⦃ r => r = boundsRef e l u ⦄ := by
  unfold rounded_ssa.BoundedWord.bounds boundsRef
  apply WP.spec_bind (finite_spec e)
  intro o ho
  subst o
  by_cases he : RoundedWordOrder.finite e.bv
  · rw [ite_eq_left he, ite_eq_right (not_not_intro he)]
    apply WP.spec_bind (down_spec l)
    intro dl hd
    cases dl with
    | none =>
      apply (WP.spec_ok _).mpr
      simp only [← hd, Option.map_none, Option.bind_none]
      rfl
    | some lo =>
      apply WP.spec_bind (min_spec lo e)
      intro lb hlb
      apply WP.spec_bind (up_spec u)
      intro du hu
      cases du with
      | none =>
        apply (WP.spec_ok _).mpr
        simp only [← hd, ← hu, Option.map_some, Option.map_none, Option.bind_some, Option.bind_none]
        rfl
      | some hi =>
        apply WP.spec_bind (max_spec hi e)
        intro ub hub
        apply (WP.spec_ok _).mpr
        simp only [← hd, ← hu, Option.map_some, Option.bind_some]
        have elo : fromIndex lo.val = lo := by
          cases lo
          simp [fromIndex,fromWord,UScalar.val]
        have ehi : fromIndex hi.val = hi := by
          cases hi
          simp [fromIndex,fromWord,UScalar.val]
        rw [elo,ehi]
        have elb : lb = fromWord (minWord lo.bv e.bv) := U64.bv_eq_imp_eq _ _ hlb
        have eub : ub = fromWord (maxWord hi.bv e.bv) := U64.bv_eq_imp_eq _ _ hub
        rw [elb,eub]
        rfl
  · rw [ite_eq_right he, ite_eq_left he]
    exact (WP.spec_ok _).mpr rfl

end AxiomADBatch.L4Wave1
