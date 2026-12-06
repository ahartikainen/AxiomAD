import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch

open scoped BigOperators

theorem shifted_exp_term_range (x m : Real) (h : x ≤ m) :
    0 < Real.exp (x-m) ∧ Real.exp (x-m) ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)⟩

theorem shifted_exp_sum_range {I : Type} (s : Finset I) (x : I → Real) (k : I)
    (hk : k ∈ s) (hmax : ∀ i ∈ s, x i ≤ x k) :
    1 ≤ (∑ i ∈ s, Real.exp (x i - x k)) ∧
      (∑ i ∈ s, Real.exp (x i - x k)) ≤ (s.card : Real) := by
  classical
  constructor
  · have h := Finset.single_le_sum (f := fun i => Real.exp (x i - x k))
      (fun i _ => (Real.exp_pos (x i - x k)).le) hk
    simpa using h
  · calc
      _ ≤ ∑ _i ∈ s, (1 : Real) := Finset.sum_le_sum (fun i hi => (shifted_exp_term_range _ _ (hmax i hi)).2)
      _ = _ := by simp

end AxiomADResearch
