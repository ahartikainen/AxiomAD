import NativeRoundedReverse
import BankAccumulatePolicy

/-! 151-native-graph-policy: Ordered extracted reverse node including repeated targets and optional second and third edges. Exploratory obligation, not a native L4 certificate. -/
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

noncomputable def optionalEdgeRef (adj : List Pair) (edge : Option rounded_ssa.Edge) (seed : Pair) : Option (List Pair) :=
  match edge with
  | none => some adj
  | some e => accumulateListRef adj e seed
noncomputable def reverseNodeListRef (adj : List Pair) (es : rounded_ssa.Edges) (seed : Pair) : Option (List Pair) := do
  let a ← accumulateListRef adj es.first seed
  let b ← optionalEdgeRef a es.second seed
  optionalEdgeRef b es.third seed
theorem reverse_node_policy (adj : Tape) (es : rounded_ssa.Edges) (seed : Pair) : rounded_ssa.reverse_node adj es seed ⦃ r => r.map (fun v => v.val) = reverseNodeListRef adj.val es seed ⦄ := by
  unfold rounded_ssa.reverse_node reverseNodeListRef
  apply WP.spec_bind (accumulate_policy adj es.first seed)
  intro o ho
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    exact (WP.spec_ok _).mpr (by simp [← ho])
  | some a =>
    simp only [Option.map_some] at ho
    cases hs : es.second <;> cases ht : es.third <;> simp only [hs,ht] at *
    next => exact (WP.spec_ok _).mpr (by simp [← ho, optionalEdgeRef])
    next e =>
      apply WP.spec_bind (accumulate_policy a e seed)
      intro r hr
      cases r <;> simp only [Option.map_none, Option.map_some] at hr <;>
        exact (WP.spec_ok _).mpr (by simp [← ho, ← hr, optionalEdgeRef])
    next e =>
      apply WP.spec_bind (accumulate_policy a e seed)
      intro r hr
      cases r <;> simp only [Option.map_none, Option.map_some] at hr <;>
        exact (WP.spec_ok _).mpr (by simp [← ho, ← hr, optionalEdgeRef])
    next e e' =>
      apply WP.spec_bind (accumulate_policy a e seed)
      intro r hr
      cases r with
      | none =>
        simp only [Option.map_none] at hr
        exact (WP.spec_ok _).mpr (by simp [← ho, ← hr, optionalEdgeRef])
      | some b =>
        simp only [Option.map_some] at hr
        apply WP.spec_bind (accumulate_policy b e' seed)
        intro s hs'
        cases s <;> simp only [Option.map_none, Option.map_some] at hs' <;>
          exact (WP.spec_ok _).mpr (by simp [← ho, ← hr, ← hs', optionalEdgeRef])

end AxiomADBatch.L4Bank1
