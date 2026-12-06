import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Inside the support of a uniform density each observation contributes
the same log-width term. Support checks must remain separate. -/
theorem uniform_inside_support_kernel {I : Type} (s : Finset I) (a b : Real) :
    (∑ _i ∈ s, -Real.log (b - a)) = -(s.card : Real) * Real.log (b - a) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end AxiomADResearch
