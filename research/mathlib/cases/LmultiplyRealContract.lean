import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch

open scoped BigOperators

theorem lmultiply_classical_jvp (a b : Real → Real) (da db x : Real)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hp : 0 < b x) :
    HasDerivAt (fun t => a t * Real.log (b t))
      (da * Real.log (b x) + a x * (db / b x)) x :=
  ha.fun_mul (hb.log (ne_of_gt hp))

theorem lmultiply_grouped {I : Type} (s : Finset I) (a : I → Real) (b : Real) :
    (∑ i ∈ s, a i * Real.log b) = (∑ i ∈ s, a i) * Real.log b := by
  rw [Finset.sum_mul]

end AxiomADResearch
