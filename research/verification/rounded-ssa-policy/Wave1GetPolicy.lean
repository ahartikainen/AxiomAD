import NativeRoundedReverse
import Wave1PartsUnique

/-! 151-native-admission: get-policy. Exploratory statement; not a native L4 certificate. -/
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

def getRef (tr : Slice Pair) (i : Usize) : Option Pair := tr.val[i.val]?

theorem get_policy (tr : Slice Pair) (i : Usize) : rounded_ssa.get tr i ⦃ r => r = getRef tr i ⦄ := by
  unfold rounded_ssa.get getRef
  try dsimp only
  split
  next hi =>
    have hb : i.val < tr.val.length := by scalar_tac
    apply WP.spec_bind (Slice.index_usize_spec tr i hb)
    intro p hp
    subst p
    simp [WP.spec_ok,hb]
  next hi =>
    have hb : ¬ i.val < tr.val.length := by scalar_tac
    simp [WP.spec_ok,hb]

end AxiomADBatch.L4Wave1
