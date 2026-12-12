import NativeRoundedReverse

/-! Exact list produced by the actual extracted reverse-initialization loop, including length zero.
Actual extracted native helper/loop contract, pending kernel audit. -/
namespace AxiomADBatch.L4Bank3
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

open Aeneas Aeneas.Std Result ControlFlow native_guards
open AxiomADResearch.NativeRoundedLocal AxiomADResearch.NativeRoundedForward AxiomADResearch.NativeRoundedReverse

theorem initial_loop_exact (n : Usize) (z : Bounded) : rounded_ssa.initial_adj_loop n z (alloc.vec.Vec.new Pair) 0#usize ⦃ a => a.val  =  List.replicate n.val (z,z) ⦄ := by
  unfold rounded_ssa.initial_adj_loop
  apply loop.spec_decr_nat (fun p : Tape × Usize => n.val-p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.val = List.replicate p.2.val (z,z)) _ _ _ ?_ ?_
  · rintro ⟨adj,k⟩ ⟨hk,hm⟩
    dsimp only at hk hm ⊢
    unfold rounded_ssa.initial_adj_loop.body
    split
    next h =>
      have hb : k.val < n.val := by scalar_tac
      have hl : adj.val.length=k.val := by simp [hm]
      apply WP.spec_bind (alloc.vec.Vec.push_spec adj (z,z) (by scalar_tac))
      intro adj' ha'
      apply WP.spec_bind (Usize.add_spec (x:=k) (y:=1#usize) (by scalar_tac))
      intro j hj
      have he : j.val=k.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨by omega,?_⟩,by omega⟩
      rw [ha',hm,he]
      simpa only [List.replicate_one] using (List.replicate_append_replicate (n:=k.val) (m:=1) (a:=(z,z)))
    next h =>
      have he : k.val=n.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [he] using hm)
  · exact ⟨Nat.zero_le _,rfl⟩

end AxiomADBatch.L4Bank3
