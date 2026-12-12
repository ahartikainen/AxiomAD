import NativeRoundedReverse
import Wave1PairAddPolicy
import Wave1PairMulPolicy

/-! 151-native-graph-policy: Actual extracted reverse accumulation exact output and rejection versus independent list reference. Exploratory obligation, not a native L4 certificate. -/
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

noncomputable def accumulateListRef (adj : List Pair) (edge : rounded_ssa.Edge) (seed : Pair) : Option (List Pair) := do
  let p ← adj[edge.target.val]?
  let contribution ← pairMulRef seed edge.coefficient
  let v ← pairAddRef p contribution
  some (adj.set edge.target.val v)
theorem accumulate_policy (adj : Tape) (edge : rounded_ssa.Edge) (seed : Pair) : rounded_ssa.accumulate adj edge seed ⦃ r => r.map (fun v => v.val) = accumulateListRef adj.val edge seed ⦄ := by
  unfold rounded_ssa.accumulate accumulateListRef
  dsimp only
  split
  next h =>
    have hbad : adj.val.length ≤ edge.target.val := by scalar_tac
    exact (WP.spec_ok _).mpr (by simp [List.getElem?_eq_none hbad])
  next h =>
    have hb : edge.target.val < adj.length := by scalar_tac
    rw [List.getElem?_eq_getElem (show edge.target.val < adj.val.length from hb)]
    apply WP.spec_bind (pair_mul_policy seed edge.coefficient)
    intro o ho
    subst o
    cases hm : pairMulRef seed edge.coefficient with
    | none => exact (WP.spec_ok _).mpr (by simp [hm])
    | some contribution =>
      apply WP.spec_bind (vec_read adj edge.target hb)
      intro p hp
      subst p
      apply WP.spec_bind (pair_add_policy adj.val[edge.target.val] contribution)
      intro o' ho'
      subst o'
      cases ha : pairAddRef adj.val[edge.target.val] contribution with
      | none => exact (WP.spec_ok _).mpr (by simp [hm,ha])
      | some v =>
        apply WP.spec_bind (vec_write adj edge.target hb)
        intro back hback
        rcases back with ⟨old,back⟩
        dsimp only at hback ⊢
        subst back
        exact (WP.spec_ok _).mpr (by simp [hm,ha,alloc.vec.Vec.set_val_eq])

end AxiomADBatch.L4Bank1
