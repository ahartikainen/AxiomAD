import NativeRoundedReverse
import Bank3LiteralBits
import Bank3InitialLoopExact

/-! Actual reverse seed initializes all zeros and replaces only the final value by exact one.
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

theorem initial_adj_exact (n : Usize) : rounded_ssa.initial_adj n ⦃ a => a.val  =  (List.replicate n.val (seedLiteral 0#u64,seedLiteral 0#u64)).set (n.val-1) (seedLiteral rounded_ssa.ONE,seedLiteral 0#u64) ⦄ := by
  unfold rounded_ssa.initial_adj
  apply WP.spec_bind (literal_bits 0#u64)
  intro z hz
  apply WP.spec_bind (initial_loop_exact n z)
  intro a ha
  split
  next h =>
    have hb : 0 < n.val := by scalar_tac
    apply WP.spec_bind (literal_bits rounded_ssa.ONE)
    intro one hone
    apply WP.spec_bind (Usize.sub_spec (x:=n) (y:=1#usize) (by scalar_tac))
    intro i hi
    have hi' : i.val=n.val-1 := hi.1
    have hl : a.val.length=n.val := by simp [ha]
    apply WP.spec_bind (vec_write a i (by have hlen : a.length=n.val := hl; omega))
    intro back hback
    apply (WP.spec_ok _).mpr
    rw [hback,alloc.vec.Vec.set_val_eq,ha,hz,hone,hi']
  next h =>
    have hn : n.val=0 := by scalar_tac
    exact (WP.spec_ok _).mpr (by simp [ha,hz,hn])

end AxiomADBatch.L4Bank3
