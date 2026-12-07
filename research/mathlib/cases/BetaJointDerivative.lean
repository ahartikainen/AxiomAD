import JointMomentContinuity

namespace AxiomADResearch.BetaJointDerivative
open JointMomentContinuity ShapeMomentCalculus IncompleteBetaShape IncompleteBetaCertificates GammaDerivativeCertificates
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2500000

abbrev Point := ℝ × (ℝ × ℝ)

def interior (p : Point) : Prop := 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < 1

theorem interior_near (p : Point) (h : interior p) : ∀ᶠ q in 𝓝 p, interior q := by
  have ha' : ContinuousAt (fun q : Point => q.1) p := continuousAt_fst
  have hb' : ContinuousAt (fun q : Point => q.2.1) p := continuousAt_fst.comp continuousAt_snd
  have hx' : ContinuousAt (fun q : Point => q.2.2) p := continuousAt_snd.comp continuousAt_snd
  have ha := continuousAt_const.eventually_lt ha' h.1
  have hb := continuousAt_const.eventually_lt hb' h.2.1
  have hx := continuousAt_const.eventually_lt hx' h.2.2.1
  have h1 := hx'.eventually_lt continuousAt_const h.2.2.2
  exact ha.and (hb.and (hx.and h1))

/-- Joint continuity of the actual beta moments on the full interior. -/
theorem beta_raw_joint_continuous (a b x : ℝ) (i j : ℕ) (h : interior (a,b,x)) :
    ContinuousAt (fun p : Point => betaRawMoment p.1 p.2.1 p.2.2 i j) (a,b,x) := by
  have ha := h.1
  have hb := h.2.1
  have hx := h.2.2.1
  have h1 := h.2.2.2
  let C := (x+1)/2
  let w : ℝ → ℝ := fun t => momentBound b j (fun _ => 1) (1-t)
  have hw : ContinuousOn w (Icc 0 C) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have hn : 1-t ≠ 0 := by dsimp [C] at ht; linarith [ht.2]
    have hc : ContinuousAt (fun z : ℝ => 1-z) t := by fun_prop
    dsimp [w,momentBound]
    exact (continuousAt_const.mul ((hc.rpow_const (Or.inl hn)).add (hc.rpow_const (Or.inl hn)))).mul continuousAt_const
  apply moving_integral_continuous (F := fun p : Point => momentIntegrand p.1 i (betaWeight p.2.1 j))
    (u := fun p : Point => p.2.2) (p := (a,b,x)) (C := C) (B := momentBound a i w)
    (continuousAt_snd.comp continuousAt_snd) hx (by dsimp [C]; linarith)
    (fun q => by unfold momentIntegrand betaWeight; fun_prop)
    (moment_bound_integrable a C i w ha (by dsimp [C]; linarith) hw)
  · have hn : ∀ᶠ q : Point in 𝓝 (a,b,x), q.1 ∈ Icc (a/2) (2*a) ∧ q.2.1 ∈ Icc (b/2) (2*b) :=
      (continuousAt_fst.eventually (Icc_mem_nhds (by linarith : a/2 < a) (by linarith : a < 2*a))).and
      ((continuousAt_fst.comp continuousAt_snd).eventually (Icc_mem_nhds (by linarith : b/2 < b) (by linarith : b < 2*b)))
    filter_upwards [hn] with q hq
    intro t ht
    have ht' : 0 < 1-t := by dsimp [C] at ht; linarith [ht.2]
    have hw' : |betaWeight q.2.1 j t| ≤ w t := by
      have hh := power_log_bound b q.2.1 (1-t) j hb hq.2 ht'
      simpa only [betaWeight,abs_mul,abs_pow,abs_of_nonneg (Real.rpow_nonneg ht'.le _),w,momentBound,abs_one,mul_one] using hh
    unfold momentIntegrand momentBound
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul (power_log_bound a q.1 t i ha hq.1 ht.1)
      (hw'.trans (le_abs_self _)) (abs_nonneg _) (mul_nonneg (pow_nonneg (by positivity) _) (add_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _)))
  · intro t ht
    have ht' : 0 < 1-t := by dsimp [C] at ht; linarith [ht.2]
    unfold momentIntegrand betaWeight
    exact (((continuousAt_const (y := t)).rpow (continuousAt_fst.sub continuousAt_const) (Or.inl ht.1.ne')).mul continuousAt_const).mul
      (((continuousAt_const (y := 1-t)).rpow ((continuousAt_fst.comp continuousAt_snd).sub continuousAt_const) (Or.inl ht'.ne')).mul continuousAt_const)

theorem beta_norm_joint_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => betaNorm q.1 q.2.1) p := by
  have h1 : ContinuousAt (fun q : Point => Real.Gamma q.1) p :=
    ContinuousAt.comp (g := Real.Gamma) (f := Prod.fst) (Real.hasDerivAt_Gamma_of_pos h.1).continuousAt continuousAt_fst
  have h2 : ContinuousAt (fun q : Point => Real.Gamma q.2.1) p :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun q : Point => q.2.1) (Real.hasDerivAt_Gamma_of_pos h.2.1).continuousAt (continuousAt_fst.comp continuousAt_snd)
  have h3 : ContinuousAt (fun q : Point => Real.Gamma (q.1+q.2.1)) p :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun q : Point => q.1+q.2.1) (Real.hasDerivAt_Gamma_of_pos (add_pos h.1 h.2.1)).continuousAt (continuousAt_fst.add (continuousAt_fst.comp continuousAt_snd))
  exact (h1.mul h2).div h3 (Real.Gamma_pos_of_pos (add_pos h.1 h.2.1)).ne'

theorem beta_moment_joint_continuous (a b x : ℝ) (i j : ℕ) (h : interior (a,b,x)) :
    ContinuousAt (fun p : Point => betaMoment p.1 p.2.1 p.2.2 i j) (a,b,x) :=
  (beta_raw_joint_continuous a b x i j h).div (beta_norm_joint_continuous _ h) (beta_norm_pos a b h.1 h.2.1).ne'

theorem beta_score_a_joint_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => scoreA q.1 q.2.1) p := by
  have ha : ContinuousAt (fun q : Point => q.1) p := continuousAt_fst
  have hb : ContinuousAt (fun q : Point => q.2.1) p := continuousAt_fst.comp continuousAt_snd
  have hab : ContinuousAt (fun q : Point => q.1+q.2.1) p := ha.add hb
  exact (ContinuousAt.comp (g := psi) (f := Prod.fst) (trigamma_derivative p.1 h.1).continuousAt ha).sub
    (ContinuousAt.comp (g := psi) (f := fun q : Point => q.1+q.2.1) (trigamma_derivative (p.1+p.2.1) (add_pos h.1 h.2.1)).continuousAt hab)

theorem beta_score_b_joint_continuous (p : Point) (h : interior p) :
    ContinuousAt (fun q : Point => scoreB q.1 q.2.1) p := by
  have ha : ContinuousAt (fun q : Point => q.1) p := continuousAt_fst
  have hb : ContinuousAt (fun q : Point => q.2.1) p := continuousAt_fst.comp continuousAt_snd
  have hab : ContinuousAt (fun q : Point => q.1+q.2.1) p := ha.add hb
  exact (ContinuousAt.comp (g := psi) (f := fun q : Point => q.2.1) (trigamma_derivative p.2.1 h.2.1).continuousAt hb).sub
    (ContinuousAt.comp (g := psi) (f := fun q : Point => q.1+q.2.1) (trigamma_derivative (p.1+p.2.1) (add_pos h.1 h.2.1)).continuousAt hab)

theorem beta_shape_a_joint_continuous (a b x : ℝ) (h : interior (a,b,x)) :
    ContinuousAt (fun p : Point => shapeA p.1 p.2.1 p.2.2) (a,b,x) :=
  (beta_moment_joint_continuous a b x 1 0 h).sub
    ((beta_score_a_joint_continuous _ h).mul (beta_moment_joint_continuous a b x 0 0 h))

theorem beta_shape_b_joint_continuous (a b x : ℝ) (h : interior (a,b,x)) :
    ContinuousAt (fun p : Point => shapeB p.1 p.2.1 p.2.2) (a,b,x) :=
  (beta_moment_joint_continuous a b x 0 1 h).sub
    ((beta_score_b_joint_continuous _ h).mul (beta_moment_joint_continuous a b x 0 0 h))

theorem beta_pdf_joint_continuous (a b x : ℝ) (h : interior (a,b,x)) :
    ContinuousAt (fun p : Point => betaPdf p.1 p.2.1 p.2.2) (a,b,x) := by
  unfold betaPdf betaDensity
  have hx : ContinuousAt (fun p : Point => p.2.2) (a,b,x) := continuousAt_snd.comp continuousAt_snd
  have hb : ContinuousAt (fun p : Point => p.2.1) (a,b,x) := continuousAt_fst.comp continuousAt_snd
  exact ((hx.rpow (continuousAt_fst.sub continuousAt_const) (Or.inl h.2.2.1.ne')).mul
    ((continuousAt_const.sub hx).rpow (hb.sub continuousAt_const) (Or.inl (sub_ne_zero.mpr h.2.2.2.ne.symm)))).div
    (beta_norm_joint_continuous _ h) (beta_norm_pos a b h.1 h.2.1).ne'

noncomputable def tripleLin (a b c : ℝ) : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ a).coprod (pairLin b c)

theorem triple_lin_apply (a b c : ℝ) (v : Point) : tripleLin a b c v = a*v.1+b*v.2.1+c*v.2.2 := by
  simp [tripleLin,pair_lin_apply,mul_comm,add_assoc]

/-- Combine the coordinatewise derivatives using continuity on the open
    interior. The inner pair derivative is established at every valid point. -/
theorem triple_derivative_of_partials (f d1 d2 d3 : ℝ → ℝ → ℝ → ℝ) (a b x : ℝ)
    (h : interior (a,b,x))
    (h1 : ∀ p : Point, interior p → HasDerivAt (fun z => f z p.2.1 p.2.2) (d1 p.1 p.2.1 p.2.2) p.1)
    (h2 : ∀ p : Point, interior p → HasDerivAt (fun z => f p.1 z p.2.2) (d2 p.1 p.2.1 p.2.2) p.2.1)
    (h3 : ∀ p : Point, interior p → HasDerivAt (f p.1 p.2.1) (d3 p.1 p.2.1 p.2.2) p.2.2)
    (c1 : ∀ p : Point, interior p → ContinuousAt (fun q : Point => d1 q.1 q.2.1 q.2.2) p)
    (c2 : ∀ p : Point, interior p → ContinuousAt (fun q : Point => d2 q.1 q.2.1 q.2.2) p)
    (c3 : ∀ p : Point, interior p → ContinuousAt (fun q : Point => d3 q.1 q.2.1 q.2.2) p) :
    HasFDerivAt (fun p : Point => f p.1 p.2.1 p.2.2) (tripleLin (d1 a b x) (d2 a b x) (d3 a b x)) (a,b,x) := by
  have hd (p : Point) (hp : interior p) : HasFDerivAt (fun q : ℝ × ℝ => f p.1 q.1 q.2)
      (pairLin (d2 p.1 p.2.1 p.2.2) (d3 p.1 p.2.1 p.2.2)) p.2 := by
    have hc : ContinuousAt (fun q : ℝ × ℝ => (p.1,q)) p.2 := continuousAt_const.prodMk continuousAt_id
    have hn := hc.eventually (interior_near p hp)
    have hd2 : ContinuousAt (fun q : ℝ × ℝ => d2 p.1 q.1 q.2) p.2 :=
      ContinuousAt.comp (g := fun q : Point => d2 q.1 q.2.1 q.2.2) (f := fun q : ℝ × ℝ => (p.1,q)) (c2 p hp) hc
    have hd3 : ContinuousAt (fun q : ℝ × ℝ => d3 p.1 q.1 q.2) p.2 :=
      ContinuousAt.comp (g := fun q : Point => d3 q.1 q.2.1 q.2.2) (f := fun q : ℝ × ℝ => (p.1,q)) (c3 p hp) hc
    exact pair_derivative_of_partials (f p.1) (d2 p.1) (d3 p.1) p.2.1 p.2.2
      (hn.mono fun q hq => h2 (p.1,q) hq) (hn.mono fun q hq => h3 (p.1,q) hq)
      hd2 hd3
  have ha := (interior_near (a,b,x) h).mono fun p hp => (h1 p hp).hasFDerivAt
  have hb := (interior_near (a,b,x) h).mono fun p hp => hd p hp
  have hc1 : ContinuousAt (fun q : Point => ContinuousLinearMap.toSpanSingleton ℝ (d1 q.1 q.2.1 q.2.2)) (a,b,x) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp (c1 _ h)
  have hc2 : ContinuousAt (fun q : Point => ContinuousLinearMap.toSpanSingleton ℝ (d2 q.1 q.2.1 q.2.2)) (a,b,x) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp (c2 _ h)
  have hc3 : ContinuousAt (fun q : Point => ContinuousLinearMap.toSpanSingleton ℝ (d3 q.1 q.2.1 q.2.2)) (a,b,x) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp (c3 _ h)
  have hc23 : ContinuousAt (fun q : Point => pairLin (d2 q.1 q.2.1 q.2.2) (d3 q.1 q.2.1 q.2.2)) (a,b,x) := by
    exact hc2.continuousLinearMapCoprod hc3
  exact (hasStrictFDerivAt_uncurry_coprod (f := fun a (q : ℝ × ℝ) => f a q.1 q.2)
    (f₁ := fun a q => ContinuousLinearMap.toSpanSingleton ℝ (d1 a q.1 q.2))
    (f₂ := fun a q => pairLin (d2 a q.1 q.2) (d3 a q.1 q.2)) ha hb hc1 hc23).hasFDerivAt

theorem beta_i_joint_derivative (a b x : ℝ) (h : interior (a,b,x)) :
    HasFDerivAt (fun p : Point => betaI p.1 p.2.1 p.2.2)
      (tripleLin (shapeA a b x) (shapeB a b x) (betaPdf a b x)) (a,b,x) := by
  apply triple_derivative_of_partials betaI shapeA shapeB betaPdf a b x h
  · intro p hp; exact beta_i_shape_a _ _ _ hp.1 hp.2.1 hp.2.2.1.le hp.2.2.2
  · intro p hp; exact beta_i_shape_b _ _ _ hp.1 hp.2.1 hp.2.2.1.le hp.2.2.2
  · intro p hp; exact beta_i_x_derivative _ _ _ hp.1 hp.2.2.1 hp.2.2.2
  · intro p hp; exact beta_shape_a_joint_continuous _ _ _ hp
  · intro p hp; exact beta_shape_b_joint_continuous _ _ _ hp
  · intro p hp; exact beta_pdf_joint_continuous _ _ _ hp

end AxiomADResearch.BetaJointDerivative
