import NativeRoundedReverse
import IntegrationReverseLoopPolicy

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration03
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- Shape checking precedes the reverse list evaluator. This covers both
    rejection branches of the extracted public-to-loop guard. -/
noncomputable def reverseGraphRef (inputs : Nat) (edges : List rounded_ssa.Edges)
    (adj : List Pair) : Option (List Pair) :=
  if inputs+edges.length=adj.length then reverseListRef inputs edges edges.length adj else none

/-- Exact guarded reverse result, with no shape or real-number premise. -/
theorem reverse_policy (inputs : Usize) (edges : Slice rounded_ssa.Edges) (adj : Tape) :
    rounded_ssa.reverse inputs edges adj ⦃ r =>
      r.map (fun v => v.val) = reverseGraphRef inputs.val edges.val adj.val ⦄ := by
  unfold rounded_ssa.reverse
  dsimp only
  split
  next h =>
    have hbad : inputs.val+edges.val.length ≠ adj.val.length := by scalar_tac
    exact (WP.spec_ok _).mpr (by simp [reverseGraphRef,hbad])
  next h =>
    have hb : inputs.val≤adj.length := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x:=alloc.vec.Vec.len adj) (y:=inputs) hb)
    intro i hi
    split
    next h' =>
      have hbad : inputs.val+edges.val.length ≠ adj.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simp [reverseGraphRef,hbad])
    next h' =>
      have hv : inputs.val+edges.length=adj.length := by scalar_tac
      unfold reverseGraphRef
      rw [ite_eq_left (show inputs.val+edges.val.length=adj.val.length from hv)]
      exact reverse_loop_policy inputs edges adj hv

end AxiomADBatch.ScalarIntegration03
