import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

theorem elementwise_product_adjoint {I : Type} (s : Finset I)
    (a b da db w : I → Real) :
    (∑ i ∈ s, w i * (da i * b i + a i * db i)) =
      (∑ i ∈ s, (w i * b i) * da i) + (∑ i ∈ s, (w i * a i) * db i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end AxiomADResearch
