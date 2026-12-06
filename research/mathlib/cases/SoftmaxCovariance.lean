import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Covariance quadratic for the diagonal-minus-rank-one softmax operator.
Centering avoids a difference of two large raw moments in the expression. -/
theorem weighted_covariance_centered {I : Type} (s : Finset I) (p v : I → Real)
    (h : (∑ i ∈ s, p i) = 1) :
    (∑ i ∈ s, p i * (v i)^2) - (∑ i ∈ s, p i * v i)^2 =
      ∑ i ∈ s, p i * (v i - (∑ j ∈ s, p j * v j))^2 := by
  let mu := ∑ j ∈ s, p j * v j
  change (∑ i ∈ s, p i * (v i)^2) - mu^2 =
    ∑ i ∈ s, p i * (v i - mu)^2
  calc
    _ = (∑ i ∈ s, p i * (v i)^2) - 2 * mu * mu + mu^2 * 1 := by ring
    _ = (∑ i ∈ s, p i * (v i)^2) - 2 * mu * (∑ i ∈ s, p i * v i) +
          mu^2 * (∑ i ∈ s, p i) := by rw [h]
    _ = ∑ i ∈ s, (p i * (v i)^2 - (2 * mu) * (p i * v i) + mu^2 * p i) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem weighted_covariance_nonnegative {I : Type} (s : Finset I) (p v : I → Real)
    (h : (∑ i ∈ s, p i) = 1) (hp : ∀ i ∈ s, 0 ≤ p i) :
    0 ≤ (∑ i ∈ s, p i * (v i)^2) - (∑ i ∈ s, p i * v i)^2 := by
  rw [weighted_covariance_centered s p v h]
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))

end AxiomADResearch
