import NativeRoundedReverse
import Wave1PartsUnique
import Wave1NearestPostUnique

/-! 151-native-admission: raw-sqrt-unique. Exploratory statement; not a native L4 certificate. -/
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

theorem raw_sqrt_unique (u : Nat) (a b : Option U64)
    (ha : sqrtPost u a) (hb : sqrtPost u b) : a = b := by
  obtain ⟨x,hx,ha⟩ := ha
  obtain ⟨y,hy,hb⟩ := hb
  have he := parts_unique u x y hx hy
  subst y
  cases x with
  | none => exact ha.trans hb.symm
  | some x =>
    by_cases h : x.negative = true ∧ x.coefficient.val ≠ 0
    · simp [h] at ha hb
      exact ha.trans hb.symm
    · simp only [h,ite_false] at ha hb
      exact nearest_post_unique _ _ a b ha hb

end AxiomADBatch.L4Wave1
