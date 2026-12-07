import BranchDomainCertificates
import InverseHyperbolicCertificates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace AxiomADResearch.InverseFunctionDerivatives
open Real Set Filter
open scoped Topology

/-- The derivative expressions refer to the real functions themselves. The
    singular endpoints are excluded rather than using totalized division. -/
theorem atan_derivative (x : ℝ) : HasDerivAt Real.arctan (1/(1+x^2)) x :=
  Real.hasDerivAt_arctan x

theorem atan_second_derivative (x : ℝ) : HasDerivAt (deriv Real.arctan) (-2*x/(1+x^2)^2) x := by
  have hd := (((hasDerivAt_id x).pow 2).const_add 1).inv (by simp; positivity)
  have he : (fun t : ℝ => (1+t^2)⁻¹) =ᶠ[𝓝 x] deriv Real.arctan :=
    Eventually.of_forall fun t => (Real.hasDerivAt_arctan' t).deriv.symm
  have hd' : HasDerivAt (fun t : ℝ => (1+t^2)⁻¹) (-2*x/(1+x^2)^2) x := by
    convert hd using 1
    · rfl
    · simp [id_eq]
  exact hd'.congr_of_eventuallyEq he.symm

theorem asin_derivative (x : ℝ) (hl : -1 < x) (hu : x < 1) :
    HasDerivAt Real.arcsin (1/Real.sqrt (1-x^2)) x :=
  Real.hasDerivAt_arcsin (by linarith) (by linarith)

theorem acos_derivative (x : ℝ) (hl : -1 < x) (hu : x < 1) :
    HasDerivAt Real.arccos (-(1/Real.sqrt (1-x^2))) x :=
  Real.hasDerivAt_arccos (by linarith) (by linarith)

/-- Derivative of the inverse square-root of a positive differentiable
    scalar: this is reused in all four inverse trig/hyperbolic HVPs. -/
theorem inv_sqrt_derivative (f : ℝ → ℝ) (d x : ℝ) (hf : HasDerivAt f d x) (hp : 0 < f x) :
    HasDerivAt (fun t => (Real.sqrt (f t))⁻¹) (-d/(2*(Real.sqrt (f x))^3)) x := by
  have hs := (hf.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  convert hs using 1
  field_simp [(Real.sqrt_pos.2 hp).ne']

theorem asin_second_derivative (x : ℝ) (hl : -1 < x) (hu : x < 1) :
    HasDerivAt (deriv Real.arcsin) (x/(Real.sqrt (1-x^2))^3) x := by
  have hf : HasDerivAt (fun t : ℝ => 1-t^2) (-2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_sub 1 using 1
    · rfl
    · simp
  have hp : 0 < 1-x^2 := by nlinarith [mul_pos (show 0 < 1+x by linarith) (show 0 < 1-x by linarith)]
  have hd := inv_sqrt_derivative _ _ _ hf hp
  have hd' : HasDerivAt (fun t : ℝ => (Real.sqrt (1-t^2))⁻¹) (x/(Real.sqrt (1-x^2))^3) x := by
    convert hd using 1
    ring
  have he : (fun t : ℝ => (Real.sqrt (1-t^2))⁻¹) =ᶠ[𝓝 x] deriv Real.arcsin := by
    filter_upwards [Ioo_mem_nhds hl hu] with t ht
    simpa only [one_div] using (asin_derivative t ht.1 ht.2).deriv.symm
  exact hd'.congr_of_eventuallyEq he.symm

theorem acos_second_derivative (x : ℝ) (hl : -1 < x) (hu : x < 1) :
    HasDerivAt (deriv Real.arccos) (-(x/(Real.sqrt (1-x^2))^3)) x := by
  have he : (fun t => -deriv Real.arcsin t) =ᶠ[𝓝 x] deriv Real.arccos := by
    filter_upwards [Ioo_mem_nhds hl hu] with t ht
    rw [(asin_derivative t ht.1 ht.2).deriv,(acos_derivative t ht.1 ht.2).deriv]
  exact (asin_second_derivative x hl hu).neg.congr_of_eventuallyEq he.symm

theorem asinh_second_derivative (x : ℝ) :
    HasDerivAt (deriv Real.arsinh) (-x/(Real.sqrt (1+x^2))^3) x := by
  have hf : HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1
    · rfl
    · simp
  have hd := inv_sqrt_derivative _ _ _ hf (by positivity)
  have hd' : HasDerivAt (fun t : ℝ => (Real.sqrt (1+t^2))⁻¹) (-x/(Real.sqrt (1+x^2))^3) x := by
    convert hd using 1
    ring
  have he : (fun t : ℝ => (Real.sqrt (1+t^2))⁻¹) =ᶠ[𝓝 x] deriv Real.arsinh :=
    Eventually.of_forall fun t => (InverseHyperbolicCertificates.asinh_derivative t).deriv.symm
  exact hd'.congr_of_eventuallyEq he.symm

theorem acosh_second_derivative (x : ℝ) (hx : 1 < x) :
    HasDerivAt (deriv Real.arcosh) (-x/(Real.sqrt (x^2-1))^3) x := by
  have hf : HasDerivAt (fun t : ℝ => t^2-1) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).sub_const 1 using 1
    · rfl
    · simp
  have hd := inv_sqrt_derivative _ _ _ hf (by nlinarith [mul_pos (show 0 < x+1 by linarith) (show 0 < x-1 by linarith)])
  have hd' : HasDerivAt (fun t : ℝ => (Real.sqrt (t^2-1))⁻¹) (-x/(Real.sqrt (x^2-1))^3) x := by
    convert hd using 1
    ring
  have he : (fun t : ℝ => (Real.sqrt (t^2-1))⁻¹) =ᶠ[𝓝 x] deriv Real.arcosh := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (InverseHyperbolicCertificates.acosh_derivative t ht).deriv.symm
  exact hd'.congr_of_eventuallyEq he.symm

theorem atanh_derivative (x : ℝ) (hl : -1 < x) (hu : x < 1) :
    HasDerivAt Real.artanh (1/(1-x^2)) x := by
  have hp : 0 < 1+x := by linarith
  have hm : 0 < 1-x := by linarith
  have hd := ((Real.hasDerivAt_log hp.ne').comp x ((hasDerivAt_id x).const_add 1)).sub
    ((Real.hasDerivAt_log hm.ne').comp x ((hasDerivAt_id x).const_sub 1))
  have he : (fun t : ℝ => (Real.log (1+t)-Real.log (1-t))/2) =ᶠ[𝓝 x] Real.artanh := by
    filter_upwards [Ioo_mem_nhds hl hu] with t ht
    rw [Real.artanh_eq_half_log ⟨ht.1.le,ht.2.le⟩,Real.log_div (by linarith [ht.1]) (by linarith [ht.2])]
    ring
  have hd' : HasDerivAt (fun t : ℝ => (Real.log (1+t)-Real.log (1-t))/2) (1/(1-x^2)) x := by
    convert hd.div_const 2 using 1
    · rfl
    · simp
      field_simp [hp.ne',hm.ne',show 1-x^2 ≠ 0 by nlinarith [mul_pos hp hm]]
      ring
  exact hd'.congr_of_eventuallyEq he.symm

theorem atanh_second_derivative (x : ℝ) (hl : -1 < x) (hu : x < 1) :
    HasDerivAt (deriv Real.artanh) (2*x/(1-x^2)^2) x := by
  have hpos : 0 < 1-x^2 := by nlinarith [mul_pos (show 0 < 1+x by linarith) (show 0 < 1-x by linarith)]
  have hd := (((hasDerivAt_id x).pow 2).const_sub 1).inv (by simpa using hpos.ne')
  have hd' : HasDerivAt (fun t : ℝ => (1-t^2)⁻¹) (2*x/(1-x^2)^2) x := by
    convert hd using 1
    · rfl
    · simp
  have he : (fun t : ℝ => (1-t^2)⁻¹) =ᶠ[𝓝 x] deriv Real.artanh := by
    filter_upwards [Ioo_mem_nhds hl hu] with t ht
    simpa only [one_div] using (atanh_derivative t ht.1 ht.2).deriv.symm
  exact hd'.congr_of_eventuallyEq he.symm

end AxiomADResearch.InverseFunctionDerivatives
