import NativeRoundedReverse
import IntegrationInputTracePolicy
import BankInputPairAdmission

/-! Scoped rounded SSA closure candidate. No automatic L4 promotion. -/
namespace AxiomADBatch.ScalarIntegration05
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open AxiomADBatch.ScalarIntegration04
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- All visited input words exist and both components are finite. The predicate
    is independent of the native input initializer and its rounding policy. -/
noncomputable def inputRangeFinite (x : Inputs) : Nat → Nat → Prop
  | 0, _ => True
  | k+1, i => match x.val[i]? with
    | none => False
    | some a => (RoundedWordOrder.finite a.value.bv ∧ RoundedWordOrder.finite a.direction.bv) ∧
        inputRangeFinite x k (i+1)

theorem input_list_admission (x : Inputs) (fuel i : Nat) (tr : List Pair) :
  inputListRef x fuel i tr = none ↔ ¬ inputRangeFinite x fuel i := by
  induction fuel generalizing i tr with
  | zero => simp [inputListRef, inputRangeFinite]
  | succ k ih =>
    cases hx : x.val[i]? with
    | none => simp [inputListRef, inputRangeFinite, hx]
    | some a =>
      cases hp : AxiomADBatch.L4Bank1.inputPairRef a with
      | none =>
        have hf := (AxiomADBatch.L4Bank1.input_pair_admission a).mp hp
        simp [inputListRef, inputRangeFinite, hx, hp]
        change RoundedWordOrder.finite a.value.bv → RoundedWordOrder.finite a.direction.bv → ¬ inputRangeFinite x k (i+1)
        exact fun hv hd => False.elim (hf ⟨hv, hd⟩)
      | some p =>
        have hf : RoundedWordOrder.finite a.value.bv ∧ RoundedWordOrder.finite a.direction.bv := by
          by_contra hn
          have hz := (AxiomADBatch.L4Bank1.input_pair_admission a).mpr hn
          rw [hp] at hz
          contradiction
        simp [inputListRef, inputRangeFinite, hx, hp, ih]
        change (¬ inputRangeFinite x k (i+1)) ↔ (RoundedWordOrder.finite a.value.bv → RoundedWordOrder.finite a.direction.bv → ¬ inputRangeFinite x k (i+1))
        exact ⟨fun hn _ _ => hn, fun h => h hf.1 hf.2⟩

end AxiomADBatch.ScalarIntegration05
