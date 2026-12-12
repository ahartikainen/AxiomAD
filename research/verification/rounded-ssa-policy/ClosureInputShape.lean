import NativeRoundedReverse
import IntegrationInputTracePolicy

/-! Scoped rounded SSA closure candidate. No automatic L4 promotion. -/
namespace AxiomADBatch.ScalarIntegration05
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open AxiomADBatch.ScalarIntegration04
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem input_list_shape (x : Inputs) (fuel i : Nat) (tr out : List Pair)
    (h : inputListRef x fuel i tr = some out) :
    out.length = tr.length + fuel ∧ ∃ tail : List Pair, out = tr ++ tail := by
  induction fuel generalizing i tr with
  | zero =>
    have he : tr = out := Option.some.inj (by simpa only [inputListRef] using h)
    subst out
    exact ⟨by simp, [], by simp⟩
  | succ k ih =>
    cases hx : x.val[i]? with
    | none => simp [inputListRef, hx] at h
    | some a =>
      cases hp : AxiomADBatch.L4Bank1.inputPairRef a with
      | none => simp [inputListRef, hx, hp] at h
      | some p =>
        have hs : inputListRef x k (i+1) (tr++[p]) = some out := by
          simpa [inputListRef, hx, hp] using h
        obtain ⟨hl, tail, ht⟩ := ih (i+1) (tr++[p]) hs
        refine ⟨?_, [p] ++ tail, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil] at hl
          omega
        · simpa only [List.append_assoc] using ht

end AxiomADBatch.ScalarIntegration05
