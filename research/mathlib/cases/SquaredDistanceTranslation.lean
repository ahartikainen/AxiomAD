import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

namespace AxiomADResearch

theorem squared_distance_common_shift (x y c : Real) :
    ((x + c) - (y + c))^2 = (x - y)^2 := by ring

end AxiomADResearch
