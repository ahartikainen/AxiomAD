import NativeRoundedReverse
import Wave1PartsUnique
import Wave1NearestPostUnique

/-! 151-native-admission: Determinism of the independent mathematical word contract.. Exploratory statement; not a native L4 certificate. -/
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

theorem raw_div_unique (u v : Nat) (a b : Option U64)
    (ha : divPost u v a) (hb : divPost u v b) : a = b := by
  obtain ⟨x,hx,ha⟩ := ha
  obtain ⟨x',hx',hb⟩ := hb
  have ex := parts_unique u x x' hx hx'
  subst x'
  cases x with
  | none => exact ha.trans hb.symm
  | some x =>
    obtain ⟨y,hy,ha⟩ := ha
    obtain ⟨y',hy',hb⟩ := hb
    have ey := parts_unique v y y' hy hy'
    subst y'
    cases y with
    | none => exact ha.trans hb.symm
    | some y =>
      by_cases hz : y.coefficient.val = 0
      · simp [hz] at ha hb
        exact ha.trans hb.symm
      · simp only [hz,ite_false] at ha hb
        exact nearest_post_unique _ _ a b ha hb

end AxiomADBatch.L4Wave1
