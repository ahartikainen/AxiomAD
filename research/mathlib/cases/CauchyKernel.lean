import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

/-- Re-express a location/scale Cauchy kernel without the standardized square.
The statistical scale must be positive. -/
theorem cauchy_scale_kernel (y mu sigma : Real) (h : 0 < sigma) :
    -Real.log sigma - Real.log (1 + ((y - mu) / sigma)^2) =
      Real.log sigma - Real.log (sigma^2 + (y - mu)^2) := by
  have hn : sigma ≠ 0 := ne_of_gt h
  have hp : 0 < sigma^2 + (y - mu)^2 := by positivity
  have he : 1 + ((y - mu) / sigma)^2 = (sigma^2 + (y - mu)^2) / sigma^2 := by
    field_simp [hn] <;> ring
  rw [he, Real.log_div (ne_of_gt hp) (pow_ne_zero 2 hn), Real.log_pow]
  ring

end AxiomADResearch
