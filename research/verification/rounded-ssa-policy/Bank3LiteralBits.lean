import NativeRoundedReverse

/-! Exact raw bounded-word representation for the initial reverse seed.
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
def seedLiteral (w : U64) : Bounded := {estimate:=w,lower:=w,upper:=w}
theorem literal_bits (w : U64) : rounded_ssa.constant w ⦃ r => r  =  seedLiteral w ⦄ := by
  simp [rounded_ssa.constant,seedLiteral]

end AxiomADBatch.L4Bank3
