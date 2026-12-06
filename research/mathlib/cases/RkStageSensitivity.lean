import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch

open scoped BigOperators

theorem rk_stage_jvp {I J : Type} (s : Finset J) (a : J → Real) (h x : Real)
    (y : I → Real → Real) (dy : I → Real) (k : J → I → Real → Real)
    (dk : J → I → Real) (hy : ∀ i, HasDerivAt (y i) (dy i) x)
    (hk : ∀ j ∈ s, ∀ i, HasDerivAt (k j i) (dk j i) x) (i : I) :
    HasDerivAt (fun t => y i t + h * (∑ j ∈ s, a j * k j i t))
      (dy i + h * (∑ j ∈ s, a j * dk j i)) x := by
  exact (hy i).fun_add ((HasDerivAt.fun_sum (fun j hj => (hk j hj i).const_mul (a j))).const_mul h)

theorem rk_embedded_error_jvp {J : Type} (s : Finset J) (a b : J → Real) (h x : Real)
    (k : J → Real → Real) (dk : J → Real) (hk : ∀ j ∈ s, HasDerivAt (k j) (dk j) x) :
    HasDerivAt (fun t => h * (∑ j ∈ s, a j * k j t) - h * (∑ j ∈ s, b j * k j t))
      (h * (∑ j ∈ s, (a j - b j) * dk j)) x := by
  have hA := (HasDerivAt.fun_sum (fun j hj => (hk j hj).const_mul (a j))).const_mul h
  have hB := (HasDerivAt.fun_sum (fun j hj => (hk j hj).const_mul (b j))).const_mul h
  apply (hA.fun_sub hB).congr_deriv
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem fixed_step_sensitivity_compose (f g : Real → Real) (df dg x : Real)
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg (f x)) :
    HasDerivAt (fun t => g (f t)) (dg * df) x := hg.comp x hf

end AxiomADResearch
