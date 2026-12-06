import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

/-- Aggregate a scalar sufficient-statistic term and a shared normalizer. -/
theorem shared_normalizer_sum {I : Type} (s : Finset I) (stat base : I -> Real)
    (eta a : Real) :
    (∑ i ∈ s, (eta * stat i - a + base i)) =
      eta * (∑ i ∈ s, stat i) - (s.card : Real) * a + (∑ i ∈ s, base i) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]

end AxiomADResearch
