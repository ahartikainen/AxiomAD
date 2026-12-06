import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

namespace AxiomADResearch

/-- Real multiply-add contract; an IEEE fused instruction rounds differently. -/
theorem fma_composed_jvp (f g h : Real → Real) (df dg dh x : Real)
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) (hh : HasDerivAt h dh x) :
    HasDerivAt (fun t => f t * g t + h t)
      (df * g x + f x * dg + dh) x :=
  (hf.fun_mul hg).fun_add hh

theorem fma_shared_factor (a b c d : Real) : a * b + a * c + d = a * (b + c) + d := by
  ring

end AxiomADResearch
