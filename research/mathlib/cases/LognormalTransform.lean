import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

/-- The lognormal log kernel is a Gaussian log kernel in log(y) plus the
Jacobian term. Use this identity for positive data and positive scale. -/
theorem lognormal_data_transform {I : Type} (s : Finset I) (y : I → Real)
    (mu sigma c : Real) :
    (∑ i ∈ s, (c - Real.log sigma - (Real.log (y i) - mu)^2 / (2 * sigma^2) - Real.log (y i))) =
      (∑ i ∈ s, (c - Real.log sigma - (Real.log (y i) - mu)^2 / (2 * sigma^2))) -
      (∑ i ∈ s, Real.log (y i)) := by
  rw [Finset.sum_sub_distrib]

end AxiomADResearch
