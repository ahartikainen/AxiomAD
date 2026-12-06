import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.EReal.Operations

namespace AxiomADResearch

open scoped BigOperators

/-- Missing mask is extended-real bottom, not a real number. -/
noncomputable def logWeight : Option Real → EReal
  | none => ⊥
  | some x => x

noncomputable def weight : Option Real → Real
  | none => 0
  | some x => Real.exp x

theorem negative_infinity_add_finite (x : Real) :
    (⊥ : EReal) + (x : EReal) = ⊥ ∧ (x : EReal) + ⊥ = ⊥ := by simp

theorem log_weight_finite (x : Real) : logWeight (some x) = (x : EReal) ∧
    weight (some x) = Real.exp x := ⟨rfl, rfl⟩

theorem log_weight_masked : logWeight none = ⊥ ∧ weight none = 0 := ⟨rfl, rfl⟩

theorem masked_log_weight_jvp (x : Real) : HasDerivAt (fun _ : Real => weight none) 0 x :=
  hasDerivAt_const x (weight none)

end AxiomADResearch
