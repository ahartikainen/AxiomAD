import NativeRoundedReverse
import Wave1LocalAddPolicy
import Wave1LocalSubPolicy
import Wave1LocalMulPolicy
import Wave1LocalNegPolicy
import Wave1LocalSquarePolicy
import Wave1LocalReciprocalPolicy
import Wave1LocalDivPolicy
import Wave1LocalSqrtPolicy
import Wave1LocalFmaPolicy

/-! 151-native-admission: Every local native opcode agrees with its independent complete policy, not only its successful enclosure.. Exploratory statement; not a native L4 certificate. -/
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

noncomputable def localRef (tr : Slice Pair) (n : exact_ssa_extended.Instruction) : Option rounded_ssa.Local :=
  match n with
  | .Add l r => local_add tr l r
  | .Sub l r => local_sub tr l r
  | .Mul l r => local_mul tr l r
  | .Neg i => local_neg tr i
  | .Square i => local_square tr i
  | .Reciprocal i => local_reciprocal tr i
  | .Div l r => local_div tr l r
  | .Sqrt i => local_sqrt tr i
  | .Fma l r t => local_fma tr l r t

theorem local_dispatch_policy (tr : Slice Pair) (n : exact_ssa_extended.Instruction) : rounded_ssa.local tr n ⦃ r => r = localRef tr n ⦄ := by
  cases n with
  | Add l r => exact local_add_policy tr l r
  | Sub l r => exact local_sub_policy tr l r
  | Mul l r => exact local_mul_policy tr l r
  | Neg i => exact local_neg_policy tr i
  | Square i => exact local_square_policy tr i
  | Reciprocal i => exact local_reciprocal_policy tr i
  | Div l r => exact local_div_policy tr l r
  | Sqrt i => exact local_sqrt_policy tr i
  | Fma l r t => exact local_fma_policy tr l r t

end AxiomADBatch.L4Wave1
