import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

theorem inverse_gamma_kernel_statistics {I : Type} (s : Finset I) (y : I → Real)
    (alpha beta c : Real) :
    (∑ i ∈ s, (c - (alpha + 1) * Real.log (y i) - beta * (y i)⁻¹)) =
      (s.card : Real) * c - (alpha + 1) * (∑ i ∈ s, Real.log (y i)) -
      beta * (∑ i ∈ s, (y i)⁻¹) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

end AxiomADResearch
