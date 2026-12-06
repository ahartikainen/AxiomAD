import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

theorem logsumexp_shift {I : Type} (s : Finset I) (x : I -> Real) (c : Real)
    (hs : s.Nonempty) :
    Real.log (∑ i ∈ s, Real.exp (x i)) =
      c + Real.log (∑ i ∈ s, Real.exp (x i - c)) := by
  have hp : 0 < ∑ i ∈ s, Real.exp (x i - c) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (x i - c)) hs
  have he : (∑ i ∈ s, Real.exp (x i)) =
      Real.exp c * (∑ i ∈ s, Real.exp (x i - c)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Real.exp_add]
    congr 1 <;> ring
  rw [he, Real.log_mul (Real.exp_ne_zero c) (ne_of_gt hp), Real.log_exp]

end AxiomADResearch
