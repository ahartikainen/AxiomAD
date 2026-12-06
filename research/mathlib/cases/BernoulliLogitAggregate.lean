import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

/-- Bernoulli logit kernel for binary observations, shared logit z.
For arbitrary real y the algebra still holds; distribution semantics require binary y. -/
theorem bernoulli_logit_group {I : Type} (s : Finset I) (y : I -> Real) (z : Real) :
    (∑ i ∈ s, (y i * z - Real.log (1 + Real.exp z))) =
      (∑ i ∈ s, y i) * z - (s.card : Real) * Real.log (1 + Real.exp z) := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]

end AxiomADResearch
