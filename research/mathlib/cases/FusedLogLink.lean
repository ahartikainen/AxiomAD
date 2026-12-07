import BernoulliLogitAggregate
import PoissonLogAggregate
import SoftplusDerivative
import SigmoidJvp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity

namespace AxiomADResearch.FusedLogLink
open scoped BigOperators

noncomputable def sigmoid (z : ℝ) : ℝ := Real.exp z/(1+Real.exp z)

/-- Sufficient statistics for a shared logit, with binary data encoded by
    Bool rather than unconstrained real numbers. -/
def successes (y : Fin n → Bool) : Nat := ∑ i, if y i then 1 else 0

noncomputable def bernoulli (count total : ℕ) (z : ℝ) : ℝ :=
  (count : ℝ)*z-(total : ℝ)*Real.log (1+Real.exp z)

noncomputable def bernoulliScore (count total : ℕ) (z : ℝ) : ℝ :=
  (count : ℝ)-(total : ℝ)*sigmoid z

noncomputable def bernoulliHessian (total : ℕ) (z : ℝ) : ℝ :=
  -(total : ℝ)*Real.exp z/(1+Real.exp z)^2

theorem successes_bound (y : Fin n → Bool) : successes y ≤ n := by
  unfold successes
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ => by cases y i <;> simp
    _ = n := by simp

theorem bernoulli_value (y : Fin n → Bool) (z : ℝ) :
    (∑ i, ((if y i then 1 else 0 : ℝ)*z-Real.log (1+Real.exp z))) = bernoulli (successes y) n z := by
  rw [bernoulli_logit_group]
  unfold bernoulli successes
  push_cast
  simp

theorem bernoulli_jvp (count total : ℕ) (z : ℝ → ℝ) (dz t : ℝ) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun x => bernoulli count total (z x)) (bernoulliScore count total (z t)*dz) t := by
  have h := (hz.const_mul (count : ℝ)).sub (((softplus_derivative (z t)).comp t hz).const_mul (total : ℝ))
  apply h.congr_deriv
  unfold bernoulliScore sigmoid
  ring

theorem bernoulli_score_jvp (count total : ℕ) (z : ℝ → ℝ) (dz t : ℝ) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun x => bernoulliScore count total (z x)) (bernoulliHessian total (z t)*dz) t := by
  have h := (((sigmoid_derivative_shared (z t)).comp t hz).const_mul (total : ℝ)).const_sub (count : ℝ)
  apply h.congr_deriv
  unfold bernoulliHessian
  ring

/-- Integer count data and fixed log-factorial offset. Its actual evaluation
    is a separate special-function and frontend-mask obligation. -/
def totalCount (y : Fin n → Nat) : Nat := ∑ i, y i

noncomputable def poisson (count total : ℕ) (offset z : ℝ) : ℝ :=
  (count : ℝ)*z-(total : ℝ)*Real.exp z-offset

noncomputable def poissonScore (count total : ℕ) (z : ℝ) : ℝ :=
  (count : ℝ)-(total : ℝ)*Real.exp z

theorem poisson_value (y : Fin n → Nat) (c : Fin n → ℝ) (z : ℝ) :
    (∑ i, ((y i : ℝ)*z-Real.exp z-c i)) = poisson (totalCount y) n (∑ i, c i) z := by
  rw [Finset.sum_sub_distrib,poisson_log_group]
  unfold poisson totalCount
  push_cast
  simp

theorem poisson_jvp (count total : ℕ) (offset : ℝ) (z : ℝ → ℝ) (dz t : ℝ) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun x => poisson count total offset (z x)) (poissonScore count total (z t)*dz) t := by
  apply (((hz.const_mul (count : ℝ)).sub (hz.exp.const_mul (total : ℝ))).sub_const offset).congr_deriv
  unfold poissonScore
  ring

theorem poisson_score_jvp (count total : ℕ) (z : ℝ → ℝ) (dz t : ℝ) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun x => poissonScore count total (z x)) (-(total : ℝ)*Real.exp (z t)*dz) t := by
  apply ((hz.exp.const_mul (total : ℝ)).const_sub (count : ℝ)).congr_deriv
  ring

/-- Offset omission has zero effect on either derivative. Shared data must
    remain fixed across every evaluation, not merely the current point. -/
theorem poisson_offset_derivatives (count total : ℕ) (offset : ℝ) :
    deriv (poisson count total offset) = deriv (poisson count total 0) := by
  funext z
  have h1 := (poisson_jvp count total offset id 1 z (hasDerivAt_id z)).deriv
  have h2 := (poisson_jvp count total 0 id 1 z (hasDerivAt_id z)).deriv
  simp only [id_eq,mul_one] at h1 h2
  exact h1.trans h2.symm

end AxiomADResearch.FusedLogLink
