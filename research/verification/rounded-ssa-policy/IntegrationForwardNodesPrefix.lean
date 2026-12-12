import NativeRoundedReverse
import IntegrationLocalContract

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

/-- The actual native forward loop extends the initial tape without changing
    any original word. The numerical invariant is the audited forwardMatches;
    it is lifted through the repaired exact local contract. -/
theorem forward_nodes_prefix (x : Inputs) (c : Code) (tr : Tape)
    (hcap : x.length+c.length ≤ exact_ssa.MAX_NODES.val)
    (hinit : tr.length=x.length ∧ listMatches pairMatches tr.val (inputReal x)) :
    rounded_ssa.forward_nodes tr c ⦃ r => success r (fun v =>
      forwardMatches x c c.length v.1 v.2 ∧
      ∃ suffix : List Pair, v.1.val = tr.val ++ suffix) ⦄ := by
  unfold rounded_ssa.forward_nodes rounded_ssa.forward_nodes_loop
  apply loop.spec_decr_nat (fun p : Tape × EdgeTape × Usize => c.length-p.2.2.val)
    (fun p => p.2.2.val ≤ c.length ∧ forwardMatches x c p.2.2.val p.1 p.2.1 ∧
      ∃ suffix : List Pair, p.1.val = tr.val ++ suffix) _ _ _ ?_ ?_
  · rintro ⟨t,e,i⟩ ⟨hi,hm,hprefix⟩
    dsimp only at hi hm hprefix ⊢
    unfold rounded_ssa.forward_nodes_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < c.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec c i hb)
      intro n hn
      have hn' : n=codeAt c i.val := by rw [codeAt,dite_eq_left (show i.val<c.val.length from hb)]; exact hn
      apply WP.spec_bind (local_contract (alloc.vec.Vec.deref t) n (forwardRef x c i.val).1)
      intro o ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
      | some z =>
        have ht : t.length=x.length+i.val := hm.1
        have he : e.length=i.val := hm.2.1
        have hmax := cap_bound
        apply WP.spec_bind (alloc.vec.Vec.push_spec t z.pair (by scalar_tac))
        intro t' ht'
        apply WP.spec_bind (alloc.vec.Vec.push_spec e z.edges (by scalar_tac))
        intro e' he'
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
        intro j hj
        have hj' : j.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hj']
          exact forward_step x c i.val t e hm z (hn' ▸ ho.2 z rfl) t' e' ht' he'
        · obtain ⟨suffix, hsuffix⟩ := hprefix
          exact ⟨suffix ++ [z.pair], by rw [ht', hsuffix, List.append_assoc]⟩
    next h =>
      have he : i.val=c.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by
        intro v hv
        cases hv
        exact ⟨by simpa only [he] using hm, hprefix⟩)
  · refine ⟨Nat.zero_le _, ⟨?_, rfl, ?_, ?_, ?_⟩, ⟨[], by simp⟩⟩
    · simpa using hinit.1
    · exact hinit.2
    · intro i hi; simp at hi
    · intro j hj; simp at hj

end AxiomADBatch.ScalarIntegration02
