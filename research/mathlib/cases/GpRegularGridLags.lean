import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Stationary squared-exponential covariance on a regular scalar grid
has entries depending only on the lag, rather than both indices. -/
theorem squared_exponential_grid_lag (origin step a ell : Real) (i j : Nat) :
    a^2 * Real.exp (-((origin + (i : Real) * step - (origin + (j : Real) * step))^2) /
      (2 * ell^2)) =
    a^2 * Real.exp (-(((i : Real) - (j : Real)) * step)^2 / (2 * ell^2)) := by
  have he : origin + (i : Real) * step - (origin + (j : Real) * step) =
      ((i : Real) - (j : Real)) * step := by ring
  rw [he]

end AxiomADResearch
