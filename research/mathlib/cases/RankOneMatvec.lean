import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch

open scoped BigOperators

theorem rank_one_matvec {I J : Type} [Fintype J]
    (u : I → Real) (v x : J → Real) (i : I) :
    (∑ j : J, (u i * v j) * x j) = u i * (∑ j : J, v j * x j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end AxiomADResearch
