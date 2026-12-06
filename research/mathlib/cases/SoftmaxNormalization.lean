import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AxiomADResearch

open scoped BigOperators

theorem softmax_normalized {I : Type} (s : Finset I) (x : I -> Real)
    (hs : s.Nonempty) :
    (∑ i ∈ s, Real.exp (x i) / (∑ j ∈ s, Real.exp (x j))) = 1 := by
  have hp : 0 < ∑ i ∈ s, Real.exp (x i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (x i)) hs
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt hp)

end AxiomADResearch
