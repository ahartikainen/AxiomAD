import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

/-- Parameter-dependent Poisson log-rate term, with data constants kept separately. -/
theorem poisson_log_group {I : Type} (s : Finset I) (y : I -> Real) (z : Real) :
    (∑ i ∈ s, (y i * z - Real.exp z)) =
      (∑ i ∈ s, y i) * z - (s.card : Real) * Real.exp z := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]

end AxiomADResearch
