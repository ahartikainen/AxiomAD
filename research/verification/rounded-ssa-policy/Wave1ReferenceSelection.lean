import NativeRoundedReverse
import Wave1PartsUnique

/-! 151-native-admission: Select a mathematical result from its independent functional relation.. Exploratory statement; not a native L4 certificate. -/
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

/-- Pure reference obtained from the independently specified unique result.
    No native execution is used in this definition. -/
noncomputable def selectPolicy {α : Type} (P : Option α → Prop) : Option α := by
  classical
  exact if h : ∃ r, P r then Classical.choose h else none

theorem reference_selection {α : Type} (P : Option α → Prop) (a : Option α)
    (h : P a) (hu : ∀ b c, P b → P c → b = c) : a = selectPolicy P := by
  unfold selectPolicy
  rw [dite_eq_left (show ∃ r, P r from ⟨a,h⟩)]
  exact hu a _ h (Classical.choose_spec ⟨a,h⟩)

end AxiomADBatch.L4Wave1
