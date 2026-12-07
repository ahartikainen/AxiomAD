import BranchDomainCertificates
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace AxiomADResearch.BranchDerivatives
open BranchDomainCertificates BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 600000

noncomputable def atanGradient (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (-p.2/(p.1^2+p.2^2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (p.1/(p.1^2+p.2^2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the actual principal angle on the slit plane.
This covers both nonzero vertical axes and the positive horizontal axis,
not the discontinuous negative horizontal axis. -/
theorem atan2_fderiv (p : ℝ × ℝ) (hp : 0 < p.1 ∨ p.2 ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ => atan2Real q.2 q.1) (atanGradient p) p := by
  let E := Complex.equivRealProdCLM.symm
  have he (q : ℝ × ℝ) : E q = ⟨q.1,q.2⟩ := rfl
  have hslit : E p ∈ Complex.slitPlane := by rw [he,Complex.mem_slitPlane_iff]; exact hp
  have h := (Complex.imCLM.hasFDerivAt (x := Complex.log (E p))).comp p
    ((Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt.comp p E.hasFDerivAt)
  convert h using 1
  · funext q
    simp only [Function.comp_def,Complex.imCLM_apply,Complex.log_im,he,atan2Real]
  · apply ContinuousLinearMap.ext
    intro q
    change (-p.2/(p.1^2+p.2^2))*q.1+(p.1/(p.1^2+p.2^2))*q.2 = ((E p)⁻¹ * E q).im
    rw [show (E p)⁻¹ * E q = E q / E p by rw [div_eq_mul_inv,mul_comm],Complex.div_im,he,he,Complex.normSq_apply]
    change _ = q.2*p.1/(p.1*p.1+p.2*p.2)-q.1*p.2/(p.1*p.1+p.2*p.2)
    ring

theorem atan2_grad_x_curve (x y : ℝ → ℝ) (t dx dy : ℝ)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (h0 : x t ≠ 0 ∨ y t ≠ 0) :
    HasDerivAt (fun u => -y u/(x u^2+y u^2))
      ((2*x t*y t*dx+(y t^2-x t^2)*dy)/(x t^2+y t^2)^2) t := by
  have hden : x t^2+y t^2 ≠ 0 := by
    rcases h0 with h | h <;> positivity
  have h := hy.neg.div ((hx.pow 2).add (hy.pow 2)) hden
  convert h using 1
  simp only [Pi.neg_apply,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat]
  field_simp [hden]
  ring

theorem atan2_grad_y_curve (x y : ℝ → ℝ) (t dx dy : ℝ)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (h0 : x t ≠ 0 ∨ y t ≠ 0) :
    HasDerivAt (fun u => x u/(x u^2+y u^2))
      (((y t^2-x t^2)*dx-2*x t*y t*dy)/(x t^2+y t^2)^2) t := by
  have hden : x t^2+y t^2 ≠ 0 := by
    rcases h0 with h | h <;> positivity
  have h := hx.div ((hx.pow 2).add (hy.pow 2)) hden
  convert h using 1
  simp only [Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat]
  field_simp [hden]
  ring

/-- Both base and exponent are active. A genuine joint Frechet derivative
rather than merely separate one-coordinate derivatives. -/
noncomputable def powerGradient (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (p.1^p.2*(p.2/p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (p.1^p.2*Real.log p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem active_power_fderiv (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasFDerivAt (fun q : ℝ × ℝ => q.1^q.2) (powerGradient p) p := by
  have hf : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hg : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := ((hf.log hp.ne').fun_mul hg).exp
  rw [← Real.rpow_def_of_pos hp] at h
  have he : (fun q : ℝ × ℝ => q.1^q.2) =ᶠ[𝓝 p] fun q => Real.exp (Real.log q.1*q.2) := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_fst hp] with q hq
    exact Real.rpow_def_of_pos hq q.2
  apply HasFDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  apply ContinuousLinearMap.ext
  intro q
  simp [powerGradient,smul_eq_mul,div_eq_mul_inv]
  ring

/-- Second-order directional rule with arbitrary active input curves. The
first derivative score is differentiated, including changing input tangents. -/
theorem power_curve_second (x y dx dy : ℝ → ℝ) (t ddx ddy : ℝ)
    (hx : HasDerivAt x (dx t) t) (hy : HasDerivAt y (dy t) t)
    (hdx : HasDerivAt dx ddx t) (hdy : HasDerivAt dy ddy t) (hp : 0 < x t) :
    HasDerivAt (fun u => x u ^ y u * (dx u/x u*y u+Real.log (x u)*dy u))
      (x t^y t*((dx t/x t*y t+Real.log (x t)*dy t)^2+
        y t*(ddx/x t-(dx t/x t)^2)+2*dx t/x t*dy t+Real.log (x t)*ddy)) t := by
  have hv := ((hx.log hp.ne').fun_mul hy).exp
  rw [← Real.rpow_def_of_pos hp] at hv
  have he : (fun u => x u ^ y u) =ᶠ[𝓝 t] fun u => Real.exp (Real.log (x u)*y u) := by
    filter_upwards [continuousAt_const.eventually_lt hx.continuousAt hp] with u hu
    exact Real.rpow_def_of_pos hu (y u)
  have hv' := hv.congr_of_eventuallyEq he
  have hd := ((hdx.div hx hp.ne').mul hy).add ((hx.log hp.ne').mul hdy)
  convert hv'.mul hd using 1
  simp only [Pi.add_apply,Pi.mul_apply,Pi.div_apply]
  field_simp [hp.ne']
  ring

/-- At a nonzero base, fixed real exponent derivatives are valid for
Mathlib's real power convention. AxiomAD separately restricts negative
bases to inactive integral exponents. -/
theorem fixed_integer_power_second (x : ℝ) (n : ℤ) (hx : x ≠ 0) :
    HasDerivAt (deriv (fun u : ℝ => u^(n:ℝ)))
      ((n:ℝ)*((n:ℝ)-1)*x^((n:ℝ)-2)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := (n:ℝ)-1) (Or.inl hx)).const_mul (n:ℝ)
  have he : deriv (fun u : ℝ => u^(n:ℝ)) =ᶠ[𝓝 x] fun u => (n:ℝ)*u^((n:ℝ)-1) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with u hu
    exact (Real.hasDerivAt_rpow_const (p := (n:ℝ)) (Or.inl hu)).deriv
  have hh := h.congr_of_eventuallyEq he
  convert hh using 1
  rw [show (n:ℝ)-1-1 = (n:ℝ)-2 by ring]
  ring

end AxiomADResearch.BranchDerivatives
