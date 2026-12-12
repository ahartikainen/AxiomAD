import NativeRoundedReverse
import BankReverseNodePolicy
import BankAccumulateListFrame
import BankAccumulateListLength

/-! Integration of audited exact native policies with existing numerical and structural contracts.
The proof batch is exploratory: no new official L4 lock is claimed. -/
namespace AxiomADBatch.ScalarIntegration01
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open AxiomADResearch AxiomADBatch.L4Wave1 AxiomADBatch.L4Bank1
open Aeneas Aeneas.Std Result native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

/-- A slot outside all present edges; duplicate edge targets are allowed. -/
def untouched (es : rounded_ssa.Edges) (i : Nat) : Prop :=
  i ≠ es.first.target.val ∧
    (∀ e, es.second = some e → i ≠ e.target.val) ∧
    (∀ e, es.third = some e → i ≠ e.target.val)

/-- Ordered optional edges preserve list length and every untouched slot,
including absent slots. No distinct-target assumption is used. -/
theorem reverse_ref_frame (adj out : List Pair) (es : rounded_ssa.Edges)
    (seed : Pair) (h : reverseNodeListRef adj es seed = some out) :
    out.length = adj.length ∧ ∀ i : Nat, untouched es i → out[i]? = adj[i]? := by
  have optional_frame : ∀ (a b : List Pair) (edge : Option rounded_ssa.Edge),
      optionalEdgeRef a edge seed = some b → b.length = a.length ∧
        ∀ i : Nat, (∀ e, edge = some e → i ≠ e.target.val) → b[i]? = a[i]? := by
    intro a b edge he
    cases edge with
    | none =>
      change some a = some b at he
      cases he
      exact ⟨rfl, fun _ _ => rfl⟩
    | some e =>
      change accumulateListRef a e seed = some b at he
      exact ⟨accumulate_list_length a b e seed he,
        fun i hi => accumulate_list_frame a b e seed i (hi e rfl) he⟩
  cases h1 : accumulateListRef adj es.first seed with
  | none => simp [reverseNodeListRef, h1] at h
  | some a =>
    cases h2 : optionalEdgeRef a es.second seed with
    | none => simp [reverseNodeListRef, h1, h2] at h
    | some b =>
      have h3 : optionalEdgeRef b es.third seed = some out := by
        simpa [reverseNodeListRef, h1, h2] using h
      obtain ⟨hlen2, hframe2⟩ := optional_frame a b es.second h2
      obtain ⟨hlen3, hframe3⟩ := optional_frame b out es.third h3
      refine ⟨hlen3.trans (hlen2.trans (accumulate_list_length adj a es.first seed h1)), ?_⟩
      intro i hi
      exact (hframe3 i hi.2.2).trans ((hframe2 i hi.2.1).trans
        (accumulate_list_frame adj a es.first seed i hi.1 h1))

end AxiomADBatch.ScalarIntegration01
