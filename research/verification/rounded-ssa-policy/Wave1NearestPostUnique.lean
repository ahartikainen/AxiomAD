import NativeRoundedReverse
import Wave1NearestUnique

/-! 151-native-admission: Unique signed rounding word, including signed zero and overflow.. Exploratory statement; not a native L4 certificate. -/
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

theorem nearest_post_unique (x : ℝ) (sign : Bool) (a b : Option U64)
    (ha : nearestPost x sign a) (hb : nearestPost x sign b) : a = b := by
  cases a with
  | none => exact False.elim ha
  | some a =>
    cases b with
    | none => exact False.elim hb
    | some b =>
      obtain ⟨k,hk,hka⟩ := ha
      obtain ⟨l,hl,hlb⟩ := hb
      have he := nearest_unique x k l hk hl
      subst l
      congr 1
      exact UScalar.eq_of_val_eq (hka.trans hlb.symm)

end AxiomADBatch.L4Wave1
