import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AxiomADResearch

theorem log_one_minus_sigmoid (x : Real) :
    Real.log (1 - Real.exp x / (1 + Real.exp x)) = -Real.log (1 + Real.exp x) := by
  have h : (1 + Real.exp x) ≠ 0 := by positivity
  have hsub : 1 - Real.exp x / (1 + Real.exp x) = 1 / (1 + Real.exp x) := by
    field_simp [h] <;> ring
  rw [hsub, Real.log_div one_ne_zero h, Real.log_one, zero_sub]

end AxiomADResearch
