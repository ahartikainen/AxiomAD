import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

theorem logit_sigmoid_inverse (x : Real) :
    Real.log ((Real.exp x / (1 + Real.exp x)) /
      (1 / (1 + Real.exp x))) = x := by
  have h : (1 + Real.exp x) ≠ 0 := by positivity
  have he : (Real.exp x / (1 + Real.exp x)) / (1 / (1 + Real.exp x)) = Real.exp x := by
    field_simp [h]
  rw [he, Real.log_exp]

end AxiomADResearch
