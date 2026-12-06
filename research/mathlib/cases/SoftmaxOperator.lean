import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

theorem softmax_structured_action {I : Type} [Fintype I] [DecidableEq I]
    (p v : I -> Real) (i : I) :
    (∑ j : I, ((if j = i then p i else 0) - p i * p j) * v j) =
      p i * v i - p i * (∑ j : I, p j * v j) := by
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
  rw [← Finset.mul_sum]
  have h : (∑ j : I, (if j = i then p i else 0) * v j) = p i * v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [h]

end AxiomADResearch
