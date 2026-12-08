import LogGammaNormalizer

namespace AxiomADResearch.DensitySufficientContracts
open scoped BigOperators
open Finset

noncomputable def lg (a : ℝ) : ℝ := Real.log (Real.Gamma a)
noncomputable def gammaLog (a b y : ℝ) : ℝ := a*Real.log b-lg a+(a-1)*Real.log y-b*y
noncomputable def gammaAgg (n s t a b : ℝ) : ℝ := n*(a*Real.log b-lg a)+(a-1)*s-b*t
noncomputable def betaNorm (a b : ℝ) : ℝ := lg a+lg b-lg (a+b)
noncomputable def betaLog (a b y : ℝ) : ℝ := -betaNorm a b+(a-1)*Real.log y+(b-1)*Real.log (1-y)
noncomputable def betaAgg (n s t a b : ℝ) : ℝ := -n*betaNorm a b+(a-1)*s+(b-1)*t

/-- Sufficient statistics preserve the entire gamma log density, including
    the shape/rate-dependent normalizer. Support admission is separate. -/
theorem gamma_aggregate {I : Type} (ix : Finset I) (y : I → ℝ) (a b : ℝ) :
    ∑ i ∈ ix, gammaLog a b (y i) = gammaAgg ix.card (∑ i ∈ ix, Real.log (y i)) (∑ i ∈ ix, y i) a b := by
  simp [gammaLog,gammaAgg,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  ring

/-- The two log statistics suffice for both active beta shapes. -/
theorem beta_aggregate {I : Type} (ix : Finset I) (y : I → ℝ) (a b : ℝ) :
    ∑ i ∈ ix, betaLog a b (y i) = betaAgg ix.card (∑ i ∈ ix, Real.log (y i)) (∑ i ∈ ix, Real.log (1-y i)) a b := by
  simp [betaLog,betaAgg,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]

noncomputable def gammaA (n s a b : ℝ) : ℝ := n*(Real.log b-realDigamma a)+s
noncomputable def gammaB (n t a b : ℝ) : ℝ := n*a/b-t
noncomputable def betaA (n s a b : ℝ) : ℝ := n*(realDigamma (a+b)-realDigamma a)+s
noncomputable def betaB (n t a b : ℝ) : ℝ := n*(realDigamma (a+b)-realDigamma b)+t

/-- Joint first derivative along an arbitrary differentiable curve. -/
theorem gamma_jvp (n s t : ℝ) (a b : ℝ → ℝ) (da db x : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hpa : 0 < a x) (hpb : 0 < b x) :
    HasDerivAt (fun z => gammaAgg n s t (a z) (b z))
      (gammaA n s (a x) (b x)*da+gammaB n t (a x) (b x)*db) x := by
  have hl := (log_gamma_classical_jvp (a x) hpa).comp x ha
  have hr := hb.log hpb.ne'
  unfold gammaAgg gammaA gammaB
  convert ((((ha.mul hr).sub hl).const_mul n).add ((ha.sub_const 1).mul_const s)).sub (hb.mul_const t) using 1
  · rfl
  · ring

theorem beta_jvp (n s t : ℝ) (a b : ℝ → ℝ) (da db x : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hpa : 0 < a x) (hpb : 0 < b x) :
    HasDerivAt (fun z => betaAgg n s t (a z) (b z))
      (betaA n s (a x) (b x)*da+betaB n t (a x) (b x)*db) x := by
  have h := log_beta_normalizer_jvp a b da db x ha hb hpa hpb
  unfold betaAgg betaA betaB betaNorm
  convert ((h.const_mul (-n)).add ((ha.sub_const 1).mul_const s)).add ((hb.sub_const 1).mul_const t) using 1
  · rfl
  · ring

/-- The two score derivatives are the rows of the analytic Hessian.
    Trigamma correspondence is an explicit premise here (the project has
    a separate positive-domain trigamma derivative theorem). -/
theorem gamma_score_a_jvp (n s : ℝ) (a b : ℝ → ℝ) (da db x ta : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hpb : 0 < b x)
    (hpsi : HasDerivAt realDigamma ta (a x)) :
    HasDerivAt (fun z => gammaA n s (a z) (b z))
      (-n*ta*da+(n/b x)*db) x := by
  unfold gammaA
  convert (((hb.log hpb.ne').sub (hpsi.comp x ha)).const_mul n).add_const s using 1
  · rfl
  · ring

theorem gamma_score_b_jvp (n t : ℝ) (a b : ℝ → ℝ) (da db x : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hpb : 0 < b x) :
    HasDerivAt (fun z => gammaB n t (a z) (b z))
      ((n/b x)*da-(n*a x/(b x)^2)*db) x := by
  unfold gammaB
  convert (((ha.const_mul n).div hb hpb.ne').sub_const t) using 1
  field_simp [hpb.ne']

theorem beta_score_a_jvp (n s : ℝ) (a b : ℝ → ℝ) (da db x ta tab : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x)
    (hpsi : HasDerivAt realDigamma ta (a x)) (hpsum : HasDerivAt realDigamma tab (a x+b x)) :
    HasDerivAt (fun z => betaA n s (a z) (b z))
      (n*(tab-ta)*da+n*tab*db) x := by
  unfold betaA
  convert (((hpsum.comp x (ha.fun_add hb)).sub (hpsi.comp x ha)).const_mul n).add_const s using 1
  · rfl
  · ring

theorem beta_score_b_jvp (n t : ℝ) (a b : ℝ → ℝ) (da db x tb tab : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x)
    (hpsi : HasDerivAt realDigamma tb (b x)) (hpsum : HasDerivAt realDigamma tab (a x+b x)) :
    HasDerivAt (fun z => betaB n t (a z) (b z))
      (n*tab*da+n*(tab-tb)*db) x := by
  unfold betaB
  convert (((hpsum.comp x (ha.fun_add hb)).sub (hpsi.comp x hb)).const_mul n).add_const t using 1
  · rfl
  · ring

/-- Recurrence used by the stable beta normalizer, expressed as log(1+b/a). -/
theorem beta_shift_a (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    betaNorm a b = betaNorm (a+1) b+Real.log (1+b/a) := by
  unfold betaNorm lg
  rw [show a+1+b = a+b+1 by ring,log_gamma_recurrence a ha,log_gamma_recurrence (a+b) (add_pos ha hb)]
  rw [show 1+b/a = (a+b)/a by field_simp [ha.ne'],Real.log_div (add_pos ha hb).ne' ha.ne']
  ring

theorem beta_shift_b (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    betaNorm a b = betaNorm a (b+1)+Real.log (1+a/b) := by
  have hs (c d : ℝ) : betaNorm c d = betaNorm d c := by unfold betaNorm; rw [add_comm c d]; ring
  rw [hs a b,beta_shift_a b a hb ha,hs (b+1) a]

/-- Log-coordinate score derivative, including an optional constant
    Jacobian score c. Specialize g' to a Hessian-direction contraction. -/
theorem log_coordinate_score (u g : ℝ → ℝ) (du dg c x : ℝ)
    (hu : HasDerivAt u du x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun z => Real.exp (u z)*g z+c)
      (Real.exp (u x)*(du*g x+dg)) x := by
  convert ((hu.exp.mul hg).add_const c) using 1
  ring

/-- The simplified log-rate Hessian avoids subtracting two large terms. -/
theorem gamma_log_rate_curvature (n t a b : ℝ) (hb : b ≠ 0) :
    b*(b*(-n*a/b^2)+gammaB n t a b) = -b*t := by
  unfold gammaB
  field_simp [hb]
  ring

/-- The log-transform Jacobian is added once; its score is constant and
    therefore its curvature is zero. -/
theorem log_jacobian_jvp (u v : ℝ → ℝ) (du dv x : ℝ)
    (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x) :
    HasDerivAt (fun z => u z+v z) (du+dv) x := hu.add hv

end AxiomADResearch.DensitySufficientContracts
