import NativeRoundedReverse
import Wave1PartsUnique

/-! 151-native-admission: constant-policy. Exploratory statement; not a native L4 certificate. -/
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

def literal (w : U64) : rounded_ssa.BoundedWord := {estimate:=w,lower:=w,upper:=w}
def oneRef := literal rounded_ssa.ONE
def twoRef := literal rounded_ssa.TWO
def halfRef := literal rounded_ssa.HALF
def zeroRef := literal 0#u64
def unaryRef (i : Usize) (p g : Pair) : rounded_ssa.Local :=
  {pair:=p,edges:={first:={target:=i,coefficient:=g},second:=none,third:=none}}
def binaryRef (l r : Usize) (p g h : Pair) : rounded_ssa.Local :=
  {pair:=p,edges:={first:={target:=l,coefficient:=g},second:=some {target:=r,coefficient:=h},third:=none}}

theorem constant_policy (w : U64) : rounded_ssa.constant w ⦃ r => r = literal w ⦄ := by
  simp [rounded_ssa.constant,literal,WP.spec_ok]

end AxiomADBatch.L4Wave1
