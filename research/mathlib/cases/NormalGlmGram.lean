import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

/-- Exact normal linear regression residual sum, expressed only in terms of
fixed data statistics yTy, XTy and XTX. No stability assertion for raw moments. -/
theorem normal_glm_gram_statistics {I J : Type} (s : Finset I) (d : Finset J)
    (X : I → J → Real) (y : I → Real) (b : J → Real) :
    (∑ i ∈ s, (y i - (∑ j ∈ d, X i j * b j))^2) =
      (∑ i ∈ s, (y i)^2) - 2 * (∑ j ∈ d, b j * (∑ i ∈ s, X i j * y i)) +
        (∑ j ∈ d, ∑ k ∈ d, b j * b k * (∑ i ∈ s, X i j * X i k)) := by
  have hc : (∑ i ∈ s, y i * (∑ j ∈ d, X i j * b j)) =
      (∑ j ∈ d, b j * (∑ i ∈ s, X i j * y i)) := by
    calc
      _ = (∑ i ∈ s, ∑ j ∈ d, b j * (X i j * y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ j ∈ d, ∑ i ∈ s, b j * (X i j * y i)) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
  have hq : (∑ i ∈ s, (∑ j ∈ d, X i j * b j)^2) =
      (∑ j ∈ d, ∑ k ∈ d, b j * b k * (∑ i ∈ s, X i j * X i k)) := by
    calc
      _ = (∑ i ∈ s, ∑ j ∈ d, ∑ k ∈ d, b j * b k * (X i j * X i k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (∑ j ∈ d, ∑ i ∈ s, ∑ k ∈ d, b j * b k * (X i j * X i k)) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
  calc
    _ = (∑ i ∈ s, ((y i)^2 - 2 * (y i * (∑ j ∈ d, X i j * b j)) +
        (∑ j ∈ d, X i j * b j)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc, hq]

end AxiomADResearch
