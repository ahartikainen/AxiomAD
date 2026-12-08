import BulkVectorContracts
import StableBoundedTransform

namespace AxiomADResearch.BulkGlmContracts
open scoped BigOperators
open BulkVectorContracts StableBoundedTransform

/-- The positive logit branch avoids the exponential of a large positive input. -/
theorem softplus_positive_branch (z : ℝ) :
    softplus z = z + Real.log (1 + Real.exp (-z)) := by
  have he : Real.exp z * (1 + Real.exp (-z)) = 1 + Real.exp z := by
    rw [mul_add,mul_one,← Real.exp_add,add_neg_cancel,Real.exp_zero,add_comm]
  unfold softplus
  rw [← he,Real.log_mul (by positivity) (by positivity),Real.log_exp]

noncomputable def bern (y z : ℝ) : ℝ := y*z-softplus z
noncomputable def bernScore (y z : ℝ) : ℝ := y-sigmoid z

/-- All four native value branches agree with the exact Bernoulli target.
    Sign restrictions are only needed for numerical stability. -/
theorem bern_stable_value (z : ℝ) (y : Bool) :
    bern (if y then 1 else 0) z =
      if 0 ≤ z then
        if y then -Real.log (1+Real.exp (-z)) else -z-Real.log (1+Real.exp (-z))
      else
        if y then z-Real.log (1+Real.exp z) else -Real.log (1+Real.exp z) := by
  by_cases hz : 0 ≤ z
  · cases y <;> simp [bern, hz, softplus_positive_branch]; ring
  · cases y <;> simp [bern, hz, softplus]

/-- Complement and negative-sigmoid formulas avoid losing a small score
    through subtraction from 1. -/
theorem bern_stable_score (z : ℝ) (y : Bool) :
    bernScore (if y then 1 else 0) z =
      if 0 ≤ z then
        if y then Real.exp (-z)/(1+Real.exp (-z)) else -1/(1+Real.exp (-z))
      else
        if y then 1/(1+Real.exp z) else -Real.exp z/(1+Real.exp z) := by
  have h := complement_sum z
  have hn := sigmoid_negative z
  have hp := sigmoid_negative (-z)
  rw [neg_neg] at hp
  have hc : 1 - sigmoid z = complement z := by linarith
  by_cases hz : 0 ≤ z
  · cases y
    · simp [bernScore,hz,neg_div]
      simpa [complement] using hp
    · simp [bernScore,hz]
      exact hc.trans hn.symm
  · cases y
    · simp [bernScore,hz,sigmoid,neg_div]
    · simp [bernScore,hz,hc,complement]

theorem bern_deriv (y z : ℝ) : HasDerivAt (bern y) (bernScore y z) z := by
  unfold bern bernScore
  simpa only [mul_one,id_eq] using ((hasDerivAt_id z).const_mul y).fun_sub (softplus_derivative z)

theorem bern_score_deriv (y z : ℝ) :
    HasDerivAt (bernScore y) (-(sigmoid z*complement z)) z := by
  unfold bernScore
  exact (sigmoid_derivative z).const_sub y

/-- Exact stable curvature on either branch, including z=0. -/
theorem bern_curvature (z : ℝ) :
    sigmoid z*complement z =
      if 0 ≤ z then Real.exp (-z)/(1+Real.exp (-z))^2
      else Real.exp z/(1+Real.exp z)^2 := by
  by_cases hz : 0 ≤ z
  · have hn := sigmoid_negative z
    have hp := sigmoid_negative (-z)
    rw [neg_neg] at hp
    rw [hp,← hn]
    simp [hz,sigmoid,complement,pow_two]
    have hd : 1 + Real.exp (-z) ≠ 0 := by positivity
    field_simp [hd]
  · simp [hz,sigmoid,complement,pow_two]
    have hd : 1 + Real.exp z ≠ 0 := by positivity
    field_simp [hd]

noncomputable def poisson (y z : ℝ) : ℝ := y*z-Real.exp z
noncomputable def poissonScore (y z : ℝ) : ℝ := y-Real.exp z

theorem poisson_deriv (y z : ℝ) : HasDerivAt (poisson y) (poissonScore y z) z := by
  unfold poisson poissonScore
  simpa only [mul_one,id_eq] using ((hasDerivAt_id z).const_mul y).fun_sub (Real.hasDerivAt_exp z)

theorem poisson_score_deriv (y z : ℝ) : HasDerivAt (poissonScore y) (-Real.exp z) z := by
  unfold poissonScore
  exact (Real.hasDerivAt_exp z).const_sub y

/-- Direct log-scale parametrization: no Jacobian is implied by the target.
    z here denotes the standardized residual, not the linear predictor. -/
noncomputable def standardize (y eta s : ℝ) : ℝ := (eta-y)*Real.exp (-s)
noncomputable def normalLane (y eta s : ℝ) : ℝ := -(1/2)*(standardize y eta s)^2-s
noncomputable def normalEtaScore (y eta s : ℝ) : ℝ := -standardize y eta s*Real.exp (-s)
noncomputable def normalScaleScore (y eta s : ℝ) : ℝ := (standardize y eta s)^2-1

theorem standardize_deriv (y : ℝ) (eta s : ℝ → ℝ) (de ds t : ℝ)
    (he : HasDerivAt eta de t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun z => standardize y (eta z) (s z))
      (de*Real.exp (-s t)-standardize y (eta t) (s t)*ds) t := by
  unfold standardize
  apply ((he.sub_const y).mul hs.neg.exp).congr_deriv
  simp only [Pi.neg_apply]
  ring

theorem normal_lane_deriv (y : ℝ) (eta s : ℝ → ℝ) (de ds t : ℝ)
    (he : HasDerivAt eta de t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun z => normalLane y (eta z) (s z))
      (normalEtaScore y (eta t) (s t)*de+normalScaleScore y (eta t) (s t)*ds) t := by
  have hz := standardize_deriv y eta s de ds t he hs
  unfold normalLane normalEtaScore normalScaleScore
  apply (((hz.pow 2).const_mul (-(1/2))).sub hs).congr_deriv
  ring

theorem normal_eta_score_deriv (y : ℝ) (eta s : ℝ → ℝ) (de ds t : ℝ)
    (he : HasDerivAt eta de t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun z => normalEtaScore y (eta z) (s z))
      (-(de*Real.exp (-s t)-2*standardize y (eta t) (s t)*ds)*Real.exp (-s t)) t := by
  unfold normalEtaScore
  apply ((standardize_deriv y eta s de ds t he hs).neg.mul hs.neg.exp).congr_deriv
  simp only [Pi.neg_apply]
  ring

theorem normal_scale_score_deriv (y : ℝ) (eta s : ℝ → ℝ) (de ds t : ℝ)
    (he : HasDerivAt eta de t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun z => normalScaleScore y (eta z) (s z))
      (2*standardize y (eta t) (s t)*(de*Real.exp (-s t)-standardize y (eta t) (s t)*ds)) t := by
  unfold normalScaleScore
  apply (((standardize_deriv y eta s de ds t he hs).pow 2).sub_const 1).congr_deriv
  ring

/-- Differentiate the *seeded* local pullback, not merely the score with
    unit seed. This accounts for a downstream nonlinear operation. -/
theorem seeded_score_deriv (w g : ℝ → ℝ) (dw dg t : ℝ)
    (hw : HasDerivAt w dw t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun z => w z*g z) (dw*g t+w t*dg) t := hw.mul hg

/-- Matrix transpose accumulation of arbitrary scalar lane derivatives.
    This combines the scalar likelihood rules with the vector pullback. -/
theorem glm_matrix_deriv {n m : Nat} (A : Fin m → Fin n → ℝ)
    (f : Fin m → ℝ → ℝ) (x : Fin n → ℝ → ℝ) (dx : Fin n → ℝ)
    (g : Fin m → ℝ) (t : ℝ) (hx : ∀ j, HasDerivAt (x j) (dx j) t)
    (hf : ∀ i, HasDerivAt (f i) (g i) (matvec A (fun j => x j t) i)) :
    HasDerivAt (fun z => ∑ i, f i (matvec A (fun j => x j z) i))
      (dot (transpose A g) dx) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hf i).comp t (matvec_deriv A x dx t hx i))
  apply h.congr_deriv
  exact matvec_pair A dx g

/-- Accumulated score tangents give the Hessian-vector product for a fixed
    design; no dense Hessian need be formed. -/
theorem glm_score_deriv {n m : Nat} (A : Fin m → Fin n → ℝ)
    (g : Fin m → ℝ → ℝ) (dg : Fin m → ℝ) (t : ℝ)
    (hg : ∀ i, HasDerivAt (g i) (dg i) t) (j : Fin n) :
    HasDerivAt (fun z => transpose A (fun i => g i z) j) (transpose A dg j) t := by
  unfold transpose
  exact HasDerivAt.fun_sum (fun i _ => (hg i).mul_const (A i j))

/-- Joint coefficient/log-scale gradient for the normal target. -/
theorem normal_matrix_deriv {n m : Nat} (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℝ → ℝ) (dx : Fin n → ℝ) (s : ℝ → ℝ) (ds t : ℝ)
    (hx : ∀ j, HasDerivAt (x j) (dx j) t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun z => ∑ i, normalLane (y i) (matvec A (fun j => x j z) i) (s z))
      (dot (transpose A (fun i => normalEtaScore (y i) (matvec A (fun j => x j t) i) (s t))) dx +
        (∑ i, normalScaleScore (y i) (matvec A (fun j => x j t) i) (s t))*ds) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    normal_lane_deriv (y i) (fun z => matvec A (fun j => x j z) i) s
      (matvec A dx i) ds t (matvec_deriv A x dx t hx i) hs)
  apply h.congr_deriv
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← dot, matvec_pair]

/-- The shared log-scale score is accumulated exactly once per lane. -/
theorem normal_scale_sum_deriv {m : Nat} (y : Fin m → ℝ) (eta : Fin m → ℝ → ℝ)
    (de : Fin m → ℝ) (s : ℝ → ℝ) (ds t : ℝ)
    (he : ∀ i, HasDerivAt (eta i) (de i) t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun z => ∑ i, normalScaleScore (y i) (eta i z) (s z))
      (∑ i, 2*standardize (y i) (eta i t) (s t)*
        (de i*Real.exp (-s t)-standardize (y i) (eta i t) (s t)*ds)) t := by
  exact HasDerivAt.fun_sum (fun i _ => normal_scale_score_deriv (y i) (eta i) s (de i) ds t (he i) hs)

end AxiomADResearch.BulkGlmContracts
