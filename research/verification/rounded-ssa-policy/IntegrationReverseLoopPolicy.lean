import NativeRoundedReverse
import IntegrationReverseNodeFrame

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration03
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open AxiomADBatch.L4Bank1 AxiomADBatch.ScalarIntegration01

/-- Independent descending list evaluator. A missing seed, missing edge
    list, or rejected ordered accumulation returns none. The seed is
    captured before all edge updates, including repeated targets. -/
noncomputable def reverseListRef (inputs : Nat) (edges : List rounded_ssa.Edges) :
    Nat → List Pair → Option (List Pair)
  | 0, adj => some adj
  | k+1, adj =>
    (adj[inputs+k]?).bind (fun seed =>
      (edges[k]?).bind (fun es =>
        (reverseNodeListRef adj es seed).bind (reverseListRef inputs edges k)))

/-- Full output equality, including none, for the complete reverse loop
    under the arena shape invariant. -/
theorem reverse_loop_policy (inputs : Usize) (edges : Slice rounded_ssa.Edges) (adj : Tape)
    (hv : inputs.val+edges.length=adj.length) :
    rounded_ssa.reverse_loop inputs edges adj (Slice.len edges) ⦃ r =>
      r.map (fun v => v.val) = reverseListRef inputs.val edges.val edges.length adj.val ⦄ := by
  unfold rounded_ssa.reverse_loop
  apply loop.spec_decr_nat (fun p : Tape×Usize => p.2.val)
    (fun p => p.2.val ≤ edges.length ∧ p.1.length=adj.length ∧
      reverseListRef inputs.val edges.val p.2.val p.1.val =
        reverseListRef inputs.val edges.val edges.length adj.val) _ _ _ ?_ ?_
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
      have hread : i.val < v.length := by omega
      apply WP.spec_bind (vec_read v i hread)
      intro seed hseed
      apply WP.spec_bind (Slice.index_usize_spec edges j hje)
      intro e hed
      have hs : v.val[inputs.val+j.val]? = some seed := by
        rw [← hi',List.getElem?_eq_getElem (show i.val<v.val.length from hread),hseed]
      have he : edges.val[j.val]? = some e := by
        rw [List.getElem?_eq_getElem (show j.val<edges.val.length from hje),hed]
      have hstep : reverseListRef inputs.val edges.val k.val v.val =
          (reverseNodeListRef v.val e seed).bind (reverseListRef inputs.val edges.val j.val) := by
        simp only [show k.val=j.val+1 by omega,reverseListRef,hs,he,Option.bind_some]
      apply WP.spec_bind (reverse_node_frame v e seed)
      intro o ho
      rw [hstep,← ho.1] at hm
      cases o with
      | none =>
        simp only [Option.map_none,Option.bind_none] at hm
        exact (WP.spec_ok _).mpr hm
      | some out =>
        simp only [Option.map_some,Option.bind_some] at hm
        have hlen : out.length=v.length := (ho.2 out rfl).1
        apply (WP.spec_ok _).mpr
        dsimp only
        exact ⟨⟨by omega,hlen.trans hl,hm⟩,by omega⟩
    next h =>
      have hz : k.val=0 := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [hz,reverseListRef,Option.map_some] using hm)
  · exact ⟨by simp,rfl,rfl⟩

end AxiomADBatch.ScalarIntegration03
