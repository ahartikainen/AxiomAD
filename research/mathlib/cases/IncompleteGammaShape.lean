import NormalizedShapeMoments
import IncompleteGammaCertificates
import ShapeMomentCalculus

namespace AxiomADResearch.IncompleteGammaShape
open ShapeMomentCalculus NormalizedShapeMoments IncompleteGammaCertificates
open GammaDerivativeCertificates Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def gammaMoment (a x : ℝ) (k : ℕ) : ℝ :=
  moment a x k (fun t => Real.exp (-t))/Real.Gamma a

noncomputable def gammaPdf (a x : ℝ) : ℝ := gammaDensity a x/Real.Gamma a

noncomputable def gammaShapeScore (a x : ℝ) : ℝ := gammaMoment a x 1-psi a*gammaMoment a x 0

noncomputable def gammaShapeHessian (a x : ℝ) : ℝ :=
  gammaMoment a x 2-2*psi a*gammaMoment a x 1+(psi a^2-trigamma a)*gammaMoment a x 0

theorem gamma_moment_zero (a x : ℝ) : gammaMoment a x 0 = gammaP a x := by
  simp [gammaMoment,moment,momentIntegrand,gammaP,gammaDensity]

theorem gamma_moment_shape (a x : ℝ) (k : ℕ) (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (fun s => gammaMoment s x k)
      (gammaMoment a x (k+1)-psi a*gammaMoment a x k) a := by
  apply normalized_deriv (moment_shape_deriv a x k _ ha hx (by fun_prop) (by fun_prop))
    (gamma_derivative_score a ha) (Real.Gamma_pos_of_pos ha).ne'

theorem gamma_moment_threshold (a x : ℝ) (k : ℕ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun y => gammaMoment a y k) (gammaPdf a x * Real.log x ^ k) x := by
  have h := (moment_threshold_deriv a x k (fun t => Real.exp (-t)) ha hx (by fun_prop) (by fun_prop) (by fun_prop)).div_const (Real.Gamma a)
  convert h using 1
  · rfl
  · unfold gammaPdf gammaDensity momentIntegrand
    ring

theorem gamma_p_shape_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (fun s => gammaP s x) (gammaShapeScore a x) a := by
  simpa only [gamma_moment_zero,gammaShapeScore,Nat.zero_add] using gamma_moment_shape a x 0 ha hx

theorem gamma_p_shape_second (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (deriv (fun s => gammaP s x)) (gammaShapeHessian a x) a := by
  have h := normalized_second (m0 := fun s => gammaMoment s x 0) (m1 := fun s => gammaMoment s x 1) (m2 := fun s => gammaMoment s x 2) (score := psi) (gamma_moment_shape a x 0 ha hx) (gamma_moment_shape a x 1 ha hx) (trigamma_derivative a ha)
  have he : (fun s => gammaShapeScore s x) =ᶠ[𝓝 a] deriv (fun s => gammaP s x) := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    exact (gamma_p_shape_derivative s x hs hx).deriv.symm
  exact (show HasDerivAt (fun s => gammaShapeScore s x) (gammaShapeHessian a x) a from h).congr_of_eventuallyEq he.symm

theorem gamma_pdf_shape_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun s => gammaPdf s x) (gammaPdf a x*(Real.log x-psi a)) a := by
  have h := normalized_deriv ((((hasDerivAt_id a).sub_const 1).const_rpow hx).mul_const (Real.exp (-x)))
    (gamma_derivative_score a ha) (Real.Gamma_pos_of_pos ha).ne'
  convert h using 1
  · rfl
  · simp [gammaPdf,gammaDensity,id_eq]; ring

/-- The actual mixed partial in shape then threshold. -/
theorem gamma_p_shape_threshold (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun y => deriv (fun s => gammaP s y) a) (gammaPdf a x*(Real.log x-psi a)) x := by
  have h := (gamma_moment_threshold a x 1 ha hx).sub ((gamma_moment_threshold a x 0 ha hx).const_mul (psi a))
  have he : (fun y => gammaShapeScore a y) =ᶠ[𝓝 x] (fun y => deriv (fun s => gammaP s y) a) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (gamma_p_shape_derivative a y ha hy.le).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  convert h using 1
  · rfl
  · ring

/-- The reverse order of the mixed partial has the same value. -/
theorem gamma_p_threshold_shape (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun s => deriv (gammaP s) x) (gammaPdf a x*(Real.log x-psi a)) a := by
  have he : (fun s => gammaPdf s x) =ᶠ[𝓝 a] (fun s => deriv (gammaP s) x) := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    exact (gamma_p_x_derivative s x hs hx).deriv.symm
  exact (gamma_pdf_shape_derivative a x ha hx).congr_of_eventuallyEq he.symm

theorem gamma_q_shape_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (fun s => gammaQ s x) (-gammaShapeScore a x) a :=
  (gamma_p_shape_derivative a x ha hx).const_sub 1

theorem gamma_q_shape_second (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (deriv (fun s => gammaQ s x)) (-gammaShapeHessian a x) a := by
  have he : (fun s => -deriv (fun z => gammaP z x) s) =ᶠ[𝓝 a] deriv (fun s => gammaQ s x) := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    rw [(gamma_q_shape_derivative s x hs hx).deriv,(gamma_p_shape_derivative s x hs hx).deriv]
  exact (gamma_p_shape_second a x ha hx).neg.congr_of_eventuallyEq he.symm

theorem gamma_q_shape_threshold (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun y => deriv (fun s => gammaQ s y) a) (-(gammaPdf a x*(Real.log x-psi a))) x := by
  have he : (fun y => -deriv (fun s => gammaP s y) a) =ᶠ[𝓝 x] (fun y => deriv (fun s => gammaQ s y) a) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [(gamma_q_shape_derivative a y ha hy.le).deriv,(gamma_p_shape_derivative a y ha hy.le).deriv]
  exact (gamma_p_shape_threshold a x ha hx).neg.congr_of_eventuallyEq he.symm

theorem gamma_q_threshold_shape (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun s => deriv (gammaQ s) x) (-(gammaPdf a x*(Real.log x-psi a))) a := by
  have he : (fun s => -deriv (gammaP s) x) =ᶠ[𝓝 a] (fun s => deriv (gammaQ s) x) := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    rw [(gamma_q_x_derivative s x hs hx).deriv,(gamma_p_x_derivative s x hs hx).deriv]
  exact (gamma_p_threshold_shape a x ha hx).neg.congr_of_eventuallyEq he.symm

end AxiomADResearch.IncompleteGammaShape
