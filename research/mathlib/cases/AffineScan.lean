import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

namespace AxiomADResearch

/-- Compose two affine state updates without evaluating the state. -/
theorem affine_scan_pair (a b c d x : Real) :
    c * (a * x + b) + d = (c * a) * x + (c * b + d) := by ring

theorem affine_scan_assoc (a b c d e f : Real) :
    (e * (c * a), e * (c * b + d) + f) =
      ((e * c) * a, (e * c) * b + (e * d + f)) := by
  congr 1 <;> ring

end AxiomADResearch
