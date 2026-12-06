import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Differentiate a family of solved linear systems entrywise. Conditional on
differentiable curves and the system equation; no solver existence theorem. -/
theorem linear_solve_tangent_equation {I J : Type} [Fintype J]
    (A : Real → I → J → Real) (z : Real → J → Real) (b : Real → I → Real)
    (dA : I → J → Real) (dz : J → Real) (db : I → Real) (x : Real)
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (dA i j) x)
    (hz : ∀ j, HasDerivAt (fun t => z t j) (dz j) x)
    (hb : ∀ i, HasDerivAt (fun t => b t i) (db i) x)
    (heq : ∀ t i, (∑ j : J, A t i j * z t j) = b t i) (i : I) :
    (∑ j : J, A x i j * dz j) = db i - (∑ j : J, dA i j * z x j) := by
  have hsum : HasDerivAt (fun t => ∑ j : J, A t i j * z t j)
      (∑ j : J, (dA i j * z x j + A x i j * dz j)) x :=
    HasDerivAt.fun_sum (fun j _ => (hA i j).fun_mul (hz j))
  have hsum' : HasDerivAt (fun t => b t i)
      (∑ j : J, (dA i j * z x j + A x i j * dz j)) x := by
    simpa only [heq] using hsum
  have hd := hsum'.unique (hb i)
  rw [Finset.sum_add_distrib] at hd
  apply eq_sub_of_add_eq
  rw [add_comm]
  exact hd

end AxiomADResearch
