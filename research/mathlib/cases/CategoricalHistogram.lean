import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch

open scoped BigOperators

noncomputable def labelCounts {I J : Type} [Fintype I] [DecidableEq J] (y : I → J) (j : J) : Real :=
  ∑ i : I, if y i = j then 1 else 0

theorem categorical_histogram_kernel {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (y : I → J) (p : J → Real) :
    (∑ i : I, Real.log (p (y i))) = (∑ j : J, labelCounts y j * Real.log (p j)) := by
  symm
  unfold labelCounts
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (y i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem categorical_histogram_jvp {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (y : I → J) (p : J → Real → Real) (d : J → Real) (x : Real)
    (hp : ∀ j, 0 < p j x) (hd : ∀ j, HasDerivAt (p j) (d j) x) :
    HasDerivAt (fun t => ∑ i : I, Real.log (p (y i) t))
      (∑ j : J, labelCounts y j * (d j / p j x)) x := by
  have heq : (fun t => ∑ i : I, Real.log (p (y i) t)) =
      (fun t => ∑ j : J, labelCounts y j * Real.log (p j t)) := by
    funext t
    exact categorical_histogram_kernel y (fun j => p j t)
  rw [heq]
  exact HasDerivAt.fun_sum (fun j _ => ((hd j).log (ne_of_gt (hp j))).const_mul (labelCounts y j))

end AxiomADResearch
