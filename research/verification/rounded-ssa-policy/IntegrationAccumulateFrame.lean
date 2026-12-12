import NativeRoundedReverse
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

/-- Exact rejection/output plus a structural guarantee for the actual native
edge update, without any real-trace or successful-admission premise. -/
theorem accumulate_frame (adj : Tape) (edge : rounded_ssa.Edge) (seed : Pair) :
    rounded_ssa.accumulate adj edge seed ⦃ r =>
      r.map (fun v => v.val) = accumulateListRef adj.val edge seed ∧
      ∀ out, r = some out → out.val.length = adj.val.length ∧
        ∀ i : Nat, i ≠ edge.target.val → out.val[i]? = adj.val[i]? ⦄ := by
  apply WP.spec_mono (accumulate_policy adj edge seed)
  intro r h
  refine ⟨h, ?_⟩
  intro out hr
  have h' : accumulateListRef adj.val edge seed = some out.val := by
    rw [hr] at h
    exact h.symm
  exact ⟨accumulate_list_length adj.val out.val edge seed h',
    fun i hi => accumulate_list_frame adj.val out.val edge seed i hi h'⟩

end AxiomADBatch.ScalarIntegration01
