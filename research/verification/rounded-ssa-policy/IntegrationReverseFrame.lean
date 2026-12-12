import NativeRoundedReverse
import IntegrationReverseLoopFrame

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

/-- The guarded native reverse entry point preserves the frame whenever it
    returns an adjoint tape. No numerical matching premise is needed. -/
theorem reverse_frame (inputs : Usize) (edges : Slice rounded_ssa.Edges) (adj : Tape)
    (hv : inputs.val+edges.length=adj.length) :
    rounded_ssa.reverse inputs edges adj ⦃ o => success o (fun out =>
      out.length = adj.length ∧
      ∀ q : Nat, untouchedAcross edges q → out.val[q]? = adj.val[q]?) ⦄ := by
  unfold rounded_ssa.reverse
  dsimp only
  split
  · exact (WP.spec_ok _).mpr (by intro out hout; contradiction)
  next h =>
    have hb : inputs.val≤adj.length := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x:=alloc.vec.Vec.len adj) (y:=inputs) hb)
    intro i _hi
    split
    · exact (WP.spec_ok _).mpr (by intro out hout; contradiction)
    · exact reverse_loop_frame inputs edges adj hv

end AxiomADBatch.ScalarIntegration02
