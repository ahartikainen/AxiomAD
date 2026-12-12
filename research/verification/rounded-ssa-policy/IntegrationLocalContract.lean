import NativeRoundedReverse
import Wave1LocalDispatchPolicy

/-! Integration of audited exact native policies with existing numerical and structural contracts.
The proof batch is exploratory: no new official L4 lock is claimed. -/
namespace AxiomADBatch.ScalarIntegration01
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open AxiomADResearch
open AxiomADBatch.L4Wave1
open Aeneas Aeneas.Std Result native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

/-- The same extracted call has both the exact admission/result policy and
its existing real-valued jet/edge enclosure. No successful-only premise. -/
theorem local_contract (tr : Slice Pair) (n : exact_ssa_extended.Instruction)
    (real : Nat → RealPair) :
    rounded_ssa.local tr n ⦃ r => r = localRef tr n ∧
      NativeRoundedLocal.success r (localMatches tr n real) ⦄ := by
  exact WP.spec_and (local_dispatch_policy tr n) (local_numerical tr n real)

end AxiomADBatch.ScalarIntegration01
