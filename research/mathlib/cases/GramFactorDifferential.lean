import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Derivative of the entries of L L^T. The factor may be rectangular;
no assumption of an existing Cholesky algorithm or its differentiability. -/
theorem gram_factor_jvp {I J : Type} [Fintype J] (L : Real → I → J → Real)
    (dL : I → J → Real) (x : Real) (h : ∀ i j, HasDerivAt (fun t => L t i j) (dL i j) x)
    (i k : I) :
    HasDerivAt (fun t => ∑ j : J, L t i j * L t k j)
      ((∑ j : J, dL i j * L x k j) + (∑ j : J, L x i j * dL k j)) x := by
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun j _ => (h i j).fun_mul (h k j))

/-- If a differentiable factorization A(t) = L(t)L(t)^T is given, its
factor tangent satisfies the differentiated reconstruction equation. -/
theorem cholesky_tangent_equation {I J : Type} [Fintype J]
    (A : Real → I → I → Real) (L : Real → I → J → Real)
    (dA : I → I → Real) (dL : I → J → Real) (x : Real)
    (hA : ∀ i k, HasDerivAt (fun t => A t i k) (dA i k) x)
    (hL : ∀ i j, HasDerivAt (fun t => L t i j) (dL i j) x)
    (heq : ∀ t i k, A t i k = ∑ j : J, L t i j * L t k j) (i k : I) :
    dA i k = (∑ j : J, dL i j * L x k j) + (∑ j : J, L x i j * dL k j) := by
  have ha : HasDerivAt (fun t => ∑ j : J, L t i j * L t k j) (dA i k) x := by
    simpa only [heq] using hA i k
  exact ha.unique (gram_factor_jvp L dL x hL i k)

end AxiomADResearch
