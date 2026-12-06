import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- NB2 count-dependent kernel with shared mean and shape. Arbitrary
per-count base terms (e.g. gamma ratios) are preserved rather than dropped. -/
theorem nb2_shared_kernel {I : Type} (s : Finset I) (y base : I → Real)
    (mu phi : Real) :
    (∑ i ∈ s, (base i + phi * Real.log phi + y i * Real.log mu -
      (y i + phi) * Real.log (mu + phi))) =
      (∑ i ∈ s, base i) + (s.card : Real) * (phi * Real.log phi) +
      (∑ i ∈ s, y i) * Real.log mu -
      ((∑ i ∈ s, y i) + (s.card : Real) * phi) * Real.log (mu + phi) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

end AxiomADResearch
