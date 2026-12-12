import NativeRoundedReverse
import BankAccumulatePolicy

/-! 151-native-graph-policy: One reverse edge leaves every non-target slot untouched. Exploratory obligation, not a native L4 certificate. -/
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


theorem accumulate_list_frame (adj out : List Pair) (edge : rounded_ssa.Edge) (seed : Pair) (i : Nat) (hne : i ≠ edge.target.val) (h : accumulateListRef adj edge seed = some out) : out[i]? = adj[i]? := by
  unfold accumulateListRef at h
  cases hp : adj[edge.target.val]? <;> simp [hp] at h
  rename_i p
  cases hm : pairMulRef seed edge.coefficient <;> simp [hm] at h
  rename_i c
  cases ha : pairAddRef p c <;> simp [ha] at h
  subst out
  simp [List.getElem?_set_ne, Ne.symm hne]

end AxiomADBatch.L4Bank1
