import NativeRoundedReverse
import BankPointPolicy

/-! 151-native-graph-policy: input pair admission. Exploratory obligation, not a native L4 certificate. -/
namespace AxiomADBatch.L4Bank1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
open AxiomADResearch AxiomADBatch.L4Wave1
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

noncomputable def inputPairRef (a : exact_matvec.ActiveWord) : Option Pair := do
  let v ← pointRef a.value
  let d ← pointRef a.direction
  some (v,d)
theorem input_pair_admission (a : exact_matvec.ActiveWord) : inputPairRef a = none ↔ Not (RoundedWordOrder.finite a.value.bv ∧ RoundedWordOrder.finite a.direction.bv) := by
  unfold inputPairRef pointRef finiteRef
  by_cases hv : RoundedWordOrder.finite a.value.bv <;> by_cases hd : RoundedWordOrder.finite a.direction.bv <;> simp [hv,hd]

end AxiomADBatch.L4Bank1
