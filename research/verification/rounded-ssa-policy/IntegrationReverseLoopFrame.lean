import NativeRoundedReverse
import IntegrationReverseNodeFrame

/-! Integration over the actual extracted rounded SSA traversal. These are
    exploratory contracts, not new official L4 certification locks. -/
namespace AxiomADBatch.ScalarIntegration02
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open AxiomADBatch.ScalarIntegration01
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- A position is untouched by every saved edge occurrence, including
    optional and repeated targets. No real trace matching is assumed. -/
def untouchedAcross (edges : Slice rounded_ssa.Edges) (i : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < edges.val.length), untouched edges.val[j] i

/-- Lift the exact native node frame invariant through all reverse iterations.
    The shape premise is the same one used by the audited numerical loop. -/
theorem reverse_loop_frame (inputs : Usize) (edges : Slice rounded_ssa.Edges) (adj : Tape)
    (hv : inputs.val+edges.length=adj.length) :
    rounded_ssa.reverse_loop inputs edges adj (Slice.len edges) ⦃ o => success o (fun out =>
      out.length = adj.length ∧
      ∀ q : Nat, untouchedAcross edges q → out.val[q]? = adj.val[q]?) ⦄ := by
  unfold rounded_ssa.reverse_loop
  apply loop.spec_decr_nat (fun p : Tape×Usize => p.2.val)
    (fun p => p.2.val ≤ edges.length ∧ p.1.length = adj.length ∧
      ∀ q : Nat, untouchedAcross edges q → p.1.val[q]? = adj.val[q]?) _ _ _ ?_ ?_
  · rintro ⟨v,k⟩ ⟨hk,hl,hm⟩
    dsimp only at hk hl hm ⊢
    unfold rounded_ssa.reverse_loop.body
    split
    next h =>
      have hb : 0 < k.val := by scalar_tac
      apply WP.spec_bind (Usize.sub_spec (x:=k) (y:=1#usize) (by scalar_tac))
      intro j hj
      have hj' : j.val=k.val-1 := hj.1
      have hje : j.val<edges.length := by omega
      have hsum : inputs.val+j.val<v.length := by omega
      apply WP.spec_bind (Usize.add_spec (x:=inputs) (y:=j) (by scalar_tac))
      intro i hi
      have hi' : i.val=inputs.val+j.val := hi
      apply WP.spec_bind (vec_read v i (by omega))
      intro seed _hseed
      apply WP.spec_bind (Slice.index_usize_spec edges j hje)
      intro e hed
      apply WP.spec_bind (reverse_node_frame v e seed)
      intro o ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by intro out hout; contradiction)
      | some out =>
        have hout := ho.2 out rfl
        have hlen : out.length = v.length := hout.1
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega, hlen.trans hl, ?_⟩, by omega⟩
        intro q hq
        have he' : untouched e q := by
          rw [hed]
          exact hq j.val hje
        exact (hout.2 q he').trans (hm q hq)
    next h =>
      exact (WP.spec_ok _).mpr (by intro out hout; cases hout; exact ⟨hl, hm⟩)
  · exact ⟨by simp, rfl, fun _ _ => rfl⟩

end AxiomADBatch.ScalarIntegration02
