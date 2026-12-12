import NativeRoundedReverse
import Wave1FiniteWordPolicy
import Wave1ConstantPolicy

/-! 151-native-graph-policy: Exact finite-word point admission and all returned bit fields. Exploratory obligation, not a native L4 certificate. -/
namespace AxiomADBatch.L4Bank1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
open AxiomADResearch AxiomADBatch.L4Wave1
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

noncomputable def pointRef (w : U64) : Option Bounded := (finiteRef w).map literal
theorem point_policy (w : U64) : rounded_ssa.BoundedWord.point w ⦃ r => r = pointRef w ⦄ := by
  unfold rounded_ssa.BoundedWord.point pointRef
  apply WP.spec_bind (finite_word_policy w)
  intro o ho
  subst o
  unfold finiteRef
  by_cases hf : RoundedWordOrder.finite w.bv
  · simp only [ite_eq_left hf]
    exact (WP.spec_ok _).mpr rfl
  · simp only [ite_eq_right hf]
    exact (WP.spec_ok _).mpr rfl

end AxiomADBatch.L4Bank1
