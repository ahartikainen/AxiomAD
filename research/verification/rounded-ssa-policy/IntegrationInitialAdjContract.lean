import NativeRoundedReverse
import Bank3InitialAdjExact

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration04
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open AxiomADBatch.L4Bank3

/-- Reuse the master campaign's exact adjoint seed, joined to its independent
    real enclosure. Setting a slot in an empty list leaves it empty. -/
def initialAdjListRef (n : Nat) : List Pair :=
  (List.replicate n (seedLiteral 0#u64,seedLiteral 0#u64)).set (n-1)
    (seedLiteral rounded_ssa.ONE,seedLiteral 0#u64)

theorem initial_adj_contract (n : Usize) : rounded_ssa.initial_adj n ⦃ a =>
    a.val=initialAdjListRef n.val ∧
    a.length=n.val ∧ listMatches pairMatches a.val (initialRef n.val) ⦄ := by
  exact WP.spec_and (initial_adj_exact n) (initial_spec n)

end AxiomADBatch.ScalarIntegration04
