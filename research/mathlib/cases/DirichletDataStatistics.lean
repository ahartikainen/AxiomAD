import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Dirichlet kernels for multiple fixed simplex observations can reuse the
column-wise log statistics, with a shared concentration-dependent normalizer. -/
theorem dirichlet_kernel_statistics {I J : Type} (s : Finset I) (d : Finset J)
    (y : I → J → Real) (alpha : J → Real) (c : Real) :
    (∑ i ∈ s, (c + (∑ j ∈ d, (alpha j - 1) * Real.log (y i j)))) =
      (s.card : Real) * c + (∑ j ∈ d, (alpha j - 1) * (∑ i ∈ s, Real.log (y i j))) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]

end AxiomADResearch
