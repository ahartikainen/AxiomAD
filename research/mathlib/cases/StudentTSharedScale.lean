import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Reexpress the Student-t scale-dependent log term using a shared
positive nu * sigma^2. The gamma-function normalizer is not changed. -/
theorem student_t_log_kernel (r nu sigma : Real) (hn : 0 < nu) (hs : 0 < sigma) :
    Real.log (1 + r^2 / (nu * sigma^2)) =
      Real.log (nu * sigma^2 + r^2) - Real.log (nu * sigma^2) := by
  have hd : 0 < nu * sigma^2 := by positivity
  have hp : 0 < nu * sigma^2 + r^2 := by positivity
  have he : 1 + r^2 / (nu * sigma^2) = (nu * sigma^2 + r^2) / (nu * sigma^2) := by
    rw [add_div, div_self (ne_of_gt hd)]
  rw [he, Real.log_div (ne_of_gt hp) (ne_of_gt hd)]

end AxiomADResearch
