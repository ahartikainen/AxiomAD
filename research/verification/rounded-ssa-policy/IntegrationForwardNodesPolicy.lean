import NativeRoundedReverse
import Wave1LocalDispatchPolicy

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration03
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open AxiomADBatch.L4Wave1

/-- Pure list reference, bounded by the remaining instruction count. A failed
    lookup, unrepresentable slice or rejected local operation returns none.
    No call to the extracted forward traversal is used. -/
noncomputable def forwardListRef (c : Code) : Nat → Nat → List Pair →
    List rounded_ssa.Edges → Option (List Pair × List rounded_ssa.Edges)
  | 0, _, tr, es => some (tr,es)
  | fuel+1, i, tr, es =>
    if h : tr.length ≤ Usize.max then
      (c.val[i]?).bind (fun n =>
        (localRef (Slice.from tr h) n).bind (fun z =>
          forwardListRef c fuel (i+1) (tr ++ [z.pair]) (es ++ [z.edges])))
    else none

/-- Exact success/rejection and complete rounded tape/ordered edge output
    for the actual extracted forward traversal under its resource bound. -/
theorem forward_nodes_policy (c : Code) (tr : Tape)
    (hcap : tr.length+c.length ≤ exact_ssa.MAX_NODES.val) :
    rounded_ssa.forward_nodes tr c ⦃ r =>
      r.map (fun v => (v.1.val,v.2.val)) = forwardListRef c c.length 0 tr.val [] ⦄ := by
  unfold rounded_ssa.forward_nodes rounded_ssa.forward_nodes_loop
  apply loop.spec_decr_nat (fun p : Tape × EdgeTape × Usize => c.length-p.2.2.val)
    (fun p => p.2.2.val ≤ c.length ∧ p.1.length=tr.length+p.2.2.val ∧
      p.2.1.length=p.2.2.val ∧
      forwardListRef c (c.length-p.2.2.val) p.2.2.val p.1.val p.2.1.val =
        forwardListRef c c.length 0 tr.val []) _ _ _ ?_ ?_
  · rintro ⟨t,e,i⟩ ⟨hi,hl,he,hm⟩
    dsimp only at hi hl he hm ⊢
    unfold rounded_ssa.forward_nodes_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < c.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec c i hb)
      intro n hn
      have hcode : c.val[i.val]? = some n := by
        rw [List.getElem?_eq_getElem (show i.val<c.val.length from hb), hn]
      have hfuel : c.length-i.val=(c.length-(i.val+1))+1 := by omega
      have hstep : forwardListRef c (c.length-i.val) i.val t.val e.val =
          (localRef (alloc.vec.Vec.deref t) n).bind (fun z =>
            forwardListRef c (c.length-(i.val+1)) (i.val+1)
              (t.val++[z.pair]) (e.val++[z.edges])) := by
        simp only [hfuel,forwardListRef,dite_eq_left (alloc.vec.Vec.property t),hcode,Option.bind_some]
        rfl
      apply WP.spec_bind (local_dispatch_policy (alloc.vec.Vec.deref t) n)
      intro o ho
      rw [hstep,← ho] at hm
      cases o with
      | none =>
        simp only [Option.bind_none] at hm
        exact (WP.spec_ok _).mpr hm
      | some z =>
        simp only [Option.bind_some] at hm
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
        refine ⟨⟨by omega,?_,?_,?_⟩,by omega⟩
        · change t'.val.length=tr.length+j.val
          rw [ht',List.length_append,List.length_singleton,show t.val.length=tr.length+i.val from hl,hj']
          omega
        · change e'.val.length=j.val
          rw [he',List.length_append,List.length_singleton,show e.val.length=i.val from he,hj']
        · rw [hj',ht',he']
          exact hm
    next h =>
      have hdone : i.val=c.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [hdone,Nat.sub_self,forwardListRef,Option.map_some] using hm)
  · exact ⟨Nat.zero_le _,by simp,rfl,rfl⟩

end AxiomADBatch.ScalarIntegration03
