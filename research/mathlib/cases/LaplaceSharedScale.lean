import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Move a common positive scale outside an absolute-residual reduction. -/
theorem laplace_kernel_statistics {I : Type} (s : Finset I) (y : I → Real)
    (mu sigma c : Real) :
    (∑ i ∈ s, (c - |y i - mu| / sigma)) =
      (s.card : Real) * c - (∑ i ∈ s, |y i - mu|) / sigma := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  simp only [div_eq_mul_inv, Finset.sum_mul]

end AxiomADResearch
