import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

theorem scalar_broadcast_adjoint {I : Type} (s : Finset I) (x : Real) (w : I → Real) :
    (∑ i ∈ s, w i * x) = (∑ i ∈ s, w i) * x := by
  rw [Finset.sum_mul]

theorem vector_broadcast_adjoint {I J : Type} [Fintype I] [Fintype J]
    (x : J → Real) (w : I → J → Real) :
    (∑ i : I, ∑ j : J, w i j * x j) =
      (∑ j : J, (∑ i : I, w i j) * x j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]

end AxiomADResearch
