import DensitySufficientContracts

namespace AxiomADResearch.PointDensityContracts
open DensitySufficientContracts

/-- The active observation contributes a third coordinate to the gamma JVP. -/
theorem gamma_point_jvp (a b y : ℝ → ℝ) (da db dy x : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hy : HasDerivAt y dy x)
    (hpa : 0 < a x) (hpb : 0 < b x) (hpy : 0 < y x) :
    HasDerivAt (fun z => gammaLog (a z) (b z) (y z))
      ((Real.log (b x)-realDigamma (a x)+Real.log (y x))*da+
        (a x/b x-y x)*db+((a x-1)/y x-b x)*dy) x := by
  have hl := (log_gamma_classical_jvp (a x) hpa).comp x ha
  have hr := hb.log hpb.ne'
  have hs := hy.log hpy.ne'
  unfold gammaLog
  convert (((ha.mul hr).sub hl).add ((ha.sub_const 1).mul hs)).sub (hb.mul hy) using 1
  · rfl
  · field_simp [hpb.ne',hpy.ne']; ring

/-- Both shape coordinates and the open-support observation are active. -/
theorem beta_point_jvp (a b y : ℝ → ℝ) (da db dy x : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hy : HasDerivAt y dy x)
    (hpa : 0 < a x) (hpb : 0 < b x) (hpy : 0 < y x) (h1 : y x < 1) :
    HasDerivAt (fun z => betaLog (a z) (b z) (y z))
      ((realDigamma (a x+b x)-realDigamma (a x)+Real.log (y x))*da+
        (realDigamma (a x+b x)-realDigamma (b x)+Real.log (1-y x))*db+
        ((a x-1)/y x-(b x-1)/(1-y x))*dy) x := by
  have hn := log_beta_normalizer_jvp a b da db x ha hb hpa hpb
  have hs := hy.log hpy.ne'
  have hy' := (hasDerivAt_const x (1:ℝ)).sub hy
  have ht := hy'.log (show 1-y x ≠ 0 by linarith)
  unfold betaLog betaNorm lg
  convert ((hn.neg.add ((ha.sub_const 1).mul hs)).add ((hb.sub_const 1).mul ht)) using 1
  simp only [Pi.sub_apply,zero_sub]
  field_simp [hpy.ne',show 1-y x ≠ 0 by linarith]; ring

/-- The third Hessian row of the gamma point density. -/
theorem gamma_observation_score_jvp (a b y : ℝ → ℝ) (da db dy x : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hy : HasDerivAt y dy x)
    (hpy : 0 < y x) :
    HasDerivAt (fun z => (a z-1)/y z-b z)
      (da/y x-db-((a x-1)/(y x)^2)*dy) x := by
  convert (((ha.sub_const 1).div hy hpy.ne').sub hb) using 1
  field_simp [hpy.ne']; ring

/-- The third Hessian row of the beta point density. -/
theorem beta_observation_score_jvp (a b y : ℝ → ℝ) (da db dy x : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hy : HasDerivAt y dy x)
    (hpy : 0 < y x) (h1 : y x < 1) :
    HasDerivAt (fun z => (a z-1)/y z-(b z-1)/(1-y z))
      (da/y x-db/(1-y x)-((a x-1)/(y x)^2+(b x-1)/(1-y x)^2)*dy) x := by
  have hy' := (hasDerivAt_const x (1:ℝ)).sub hy
  have hne : 1-y x ≠ 0 := by linarith
  convert (((ha.sub_const 1).div hy hpy.ne').sub ((hb.sub_const 1).div hy' hne)) using 1
  simp only [Pi.sub_apply,zero_sub]
  field_simp [hpy.ne',hne]; ring

/-- Cancellation-free gamma front: the exact Stirling correction is a
    supplied quantity. This identity does not bound its approximation. -/
theorem gamma_front_centered (a z c C : ℝ) (ha : 0 < a) (hz : 0 < z)
    (hc : lg a = (a-1/2)*Real.log a-a+C+c) :
    a*Real.log z-z-lg a =
      a*(Real.log (1+(z-a)/a)-(z-a)/a)+(1/2)*Real.log a-C-c := by
  rw [hc,show 1+(z-a)/a = z/a by field_simp [ha.ne']; ring,
    Real.log_div hz.ne' ha.ne']
  field_simp [ha.ne']; ring

/-- Common density prefactor cancels in a direct-tail hazard. -/
theorem shared_prefactor_hazard (f h x : ℝ) (hf : f ≠ 0) (hh : h ≠ 0) (hx : x ≠ 0) :
    (f/x)/(f*h) = 1/(x*h) := by
  field_simp [hf,hh,hx]

/-- A log-tail curvature is the product of its signed hazard and the
    difference between the density score and hazard. -/
theorem log_tail_curvature_identity (t d s : ℝ) (ht : t ≠ 0) :
    (s*d*t-d*d)/t^2 = (d/t)*(s-d/t) := by
  field_simp [ht]

end AxiomADResearch.PointDensityContracts
