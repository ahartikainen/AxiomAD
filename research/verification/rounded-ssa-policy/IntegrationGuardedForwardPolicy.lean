import NativeRoundedReverse
import IntegrationInputTraceContract
import IntegrationForwardNodesPolicy

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration04
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open AxiomADBatch.ScalarIntegration03

/-- The guarded forward reference is independent of native traversal and
    handles the empty program, total node cap, and every local rejection. -/
noncomputable def forwardGraphRef (x : Inputs) (c : Code) : Option (List Pair × List rounded_ssa.Edges) :=
  if 0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val then
    (inputListRef x x.length 0 []).bind (fun tr => forwardListRef c c.length 0 tr [])
  else none

theorem guarded_forward_policy (x : Inputs) (c : Code) : rounded_ssa.forward x c ⦃ r =>
    r.map (fun v => (v.1.val,v.2.val)) = forwardGraphRef x c ⦄ := by
  unfold rounded_ssa.forward
  dsimp only
  split
  next h =>
    have hb : ¬ (0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val) := by scalar_tac
    exact (WP.spec_ok _).mpr (by simp only [forwardGraphRef,ite_eq_right hb,Option.map_none])
  next h =>
    have hx : x.length ≤ exact_ssa.MAX_NODES.val := by scalar_tac
    split
    next h =>
      have hb : ¬ (0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val) := by scalar_tac
      exact (WP.spec_ok _).mpr (by simp only [forwardGraphRef,ite_eq_right hb,Option.map_none])
    next h =>
      have hc : c.length ≤ exact_ssa.MAX_NODES.val := by scalar_tac
      have hmax := cap_bound
      apply WP.spec_bind (Usize.add_spec (x:=Slice.len x) (y:=Slice.len c) (by scalar_tac))
      intro total ht
      have ht' : total.val=x.length+c.length := ht
      split
      next h =>
        have hb : ¬ (0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val) := by scalar_tac
        exact (WP.spec_ok _).mpr (by simp only [forwardGraphRef,ite_eq_right hb,Option.map_none])
      next h =>
        have hn : 0 < x.length+c.length := by scalar_tac
        split
        next h =>
          have hb : ¬ (0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val) := by scalar_tac
          exact (WP.spec_ok _).mpr (by simp only [forwardGraphRef,ite_eq_right hb,Option.map_none])
        next h =>
          have hcap : x.length+c.length ≤ exact_ssa.MAX_NODES.val := by scalar_tac
          unfold forwardGraphRef
          rw [ite_eq_left (show 0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val from ⟨hn,hcap⟩)]
          apply WP.spec_bind (input_trace_contract x)
          intro o ho
          rw [← ho.1]
          cases o with
          | none => exact (WP.spec_ok _).mpr rfl
          | some tr =>
            have hl := (ho.2 tr rfl).1
            have hct : tr.length+c.length ≤ exact_ssa.MAX_NODES.val := by rw [hl]; exact hcap
            exact forward_nodes_policy c tr hct

end AxiomADBatch.ScalarIntegration04
