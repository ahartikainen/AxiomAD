import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch

open scoped BigOperators

/-- For dimension K and 1-based k >= 2, w_k=K-k. The LKJ Cholesky kernel
is sum (w_k + 2 eta - 2) log(L_kk), apart from its normalizer. -/
theorem lkj_diagonal_statistics {I : Type} (s : Finset I) (w diag : I → Real) (eta : Real) :
    (∑ i ∈ s, (w i + 2 * eta - 2) * Real.log (diag i)) =
      (∑ i ∈ s, w i * Real.log (diag i)) +
        (2 * eta - 2) * (∑ i ∈ s, Real.log (diag i)) := by
  calc
    _ = (∑ i ∈ s, (w i * Real.log (diag i) + (2 * eta - 2) * Real.log (diag i))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem lkj_joint_diagonal_jvp {I : Type} (s : Finset I) (w : I → Real)
    (diag : I → Real → Real) (dd : I → Real) (eta : Real → Real) (de x : Real)
    (he : HasDerivAt eta de x) (hd : ∀ i ∈ s, HasDerivAt (diag i) (dd i) x)
    (hp : ∀ i ∈ s, 0 < diag i x) :
    HasDerivAt (fun t => ∑ i ∈ s, (w i + 2 * eta t - 2) * Real.log (diag i t))
      (∑ i ∈ s, (2 * de * Real.log (diag i x) +
        (w i + 2 * eta x - 2) * (dd i / diag i x))) x := by
  apply HasDerivAt.fun_sum
  intro i hi
  exact (((he.const_mul 2).const_add (w i)).sub_const 2).fun_mul ((hd i hi).log (ne_of_gt (hp i hi)))

end AxiomADResearch
