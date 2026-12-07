import WeightedProbabilityIntegrals

namespace AxiomADResearch.IncompleteGammaCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open LogGammaCertificate WeightedProbabilityIntegrals Real Set MeasureTheory
open scoped Topology

noncomputable def gammaDensity (a t : ℝ) : ℝ := t^(a-1)*Real.exp (-t)
noncomputable def gammaP (a x : ℝ) : ℝ := (∫ t in 0..x, gammaDensity a t)/Real.Gamma a
noncomputable def gammaQ (a x : ℝ) : ℝ := 1-gammaP a x

theorem gamma_integrable (a l r : ℝ) (ha : 0 < a) :
    IntervalIntegrable (gammaDensity a) volume l r := by
  exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a-1)).mul_continuousOn (by fun_prop)

/-- Upper regularized Gamma agrees with the normalized improper tail, not
    merely a convention for the complementary lower CDF. -/
theorem gamma_q_tail (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    gammaQ a x = (∫ t in Ioi x, gammaDensity a t)/Real.Gamma a := by
  have hi : IntegrableOn (gammaDensity a) (Ioi 0) := by
    change IntegrableOn (fun t : ℝ => t^(a-1)*Real.exp (-t)) (Ioi 0)
    simpa only [mul_comm] using Real.GammaIntegral_convergent ha
  have h1 := hi.mono_set (show Ioc 0 x ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have h2 := hi.mono_set (show Ioi x ⊆ Ioi 0 from fun _ ht => hx.trans_lt ht)
  have hd : Disjoint (Ioc (0:ℝ) x) (Ioi x) := by
    rw [Set.disjoint_left]; intro t ht hs; exact (not_lt_of_ge ht.2) hs
  have hu : Ioc (0:ℝ) x ∪ Ioi x = Ioi 0 := by
    ext t; simp only [mem_union,mem_Ioc,mem_Ioi]; constructor
    · rintro (h|h) <;> linarith
    · intro h; by_cases htx : t ≤ x
      · exact Or.inl ⟨h,htx⟩
      · exact Or.inr (lt_of_not_ge htx)
  have hs := setIntegral_union hd measurableSet_Ioi h1 h2
  rw [hu,← intervalIntegral.integral_of_le hx] at hs
  have hg : Real.Gamma a = ∫ t in Ioi 0, gammaDensity a t := by
    rw [Real.Gamma_eq_integral ha]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp [gammaDensity,mul_comm]
  rw [← hg] at hs
  unfold gammaQ gammaP
  field_simp [(Real.Gamma_pos_of_pos ha).ne']
  linarith

def gammaCell (a l r : ℚ) (order : ℕ) : Option Bounds := do
  let m ← powerMass a l r order
  let low ← expFull (-r) order
  let high ← expFull (-l) order
  pure (product m ⟨low.lo,high.hi⟩)

theorem gamma_cell_sound (a l r : ℚ) (order : ℕ) (b : Bounds)
    (h : gammaCell a l r order = some b) : b.encloses (∫ t in (l:ℝ)..(r:ℝ), gammaDensity a t) := by
  unfold gammaCell at h
  cases hm : powerMass a l r order <;> simp [hm] at h
  next m =>
    cases hl : expFull (-r) order <;> simp [hl] at h
    next low =>
      cases hh : expFull (-l) order <;> simp [hh] at h
      next high =>
        subst b
        obtain ⟨ha,hlo,hr,he⟩ := power_mass_sound _ _ _ _ _ hm
        have hl' := exp_full_sound _ _ _ hl
        have hh' := exp_full_sound _ _ _ hh
        push_cast at hl' hh'
        apply weighted_product_sound (a:ℝ) l r m ⟨low.lo,high.hi⟩ (fun t => Real.exp (-t))
          (by exact_mod_cast ha) (by exact_mod_cast hlo) (by exact_mod_cast hr) (by fun_prop) _ he
        intro t ht
        exact ⟨hl'.1.trans (Real.exp_monotone (by linarith [ht.2])),
          (Real.exp_monotone (by linarith [ht.1])).trans hh'.2⟩

/-- Resource-bounded numerical reference for arbitrary positive shape.
    Normalization is independently enclosed, and the denominator must be
    certified away from zero. -/
def gammaPFull (a x : ℚ) (depth n order : ℕ) : Option Bounds :=
  if 0 < a ∧ 0 ≤ x then do
    let b ← splitIntegral (fun l r => gammaCell a l r order) depth 0 x
    let g ← gammaFull a n order
    quotient b g
  else none

theorem gamma_p_full_sound (a x : ℚ) (depth n order : ℕ) (b : Bounds)
    (h : gammaPFull a x depth n order = some b) :
    0 < a ∧ 0 ≤ x ∧ b.encloses (gammaP a x) := by
  unfold gammaPFull at h
  split at h
  next hx =>
    cases hb : splitIntegral (fun l r => gammaCell a l r order) depth 0 x <;> simp [hb] at h
    next c =>
      cases hg : gammaFull a n order <;> simp [hg] at h
      next g =>
        have ha : 0 < (a:ℝ) := by exact_mod_cast hx.1
        have he := split_integral_sound _ (gammaDensity a) 0 x
          (fun l r v _ _ _ hh => gamma_cell_sound a l r order v hh)
          (fun l r _ _ _ => gamma_integrable a l r ha) depth 0 x c le_rfl hx.2 le_rfl hb
        have hv := (quotient_sound _ _ _ _ _ he (gamma_full_sound _ _ _ _ hg).2 h).2
        exact ⟨hx.1,hx.2,by simpa only [Rat.cast_zero,gammaP] using hv⟩
  next _ => contradiction

def gammaQFull (a x : ℚ) (depth n order : ℕ) : Option Bounds :=
  (gammaPFull a x depth n order).map (fun b => shift (neg b) 1)

theorem gamma_q_full_sound (a x : ℚ) (depth n order : ℕ) (b : Bounds)
    (h : gammaQFull a x depth n order = some b) :
    0 < a ∧ 0 ≤ x ∧ b.encloses (gammaQ a x) := by
  unfold gammaQFull at h
  cases ha : gammaPFull a x depth n order <;> simp [ha] at h
  next c =>
    subst b
    obtain ⟨hp,hx,he⟩ := gamma_p_full_sound _ _ _ _ _ _ ha
    exact ⟨hp,hx,by simpa only [gammaQ,Rat.cast_one,sub_eq_add_neg,add_comm] using shift_sound _ 1 _ (neg_sound _ _ he)⟩

/-- Exact first derivative in the threshold. No shape derivative claim. -/
theorem gamma_p_x_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (gammaP a) (gammaDensity a x/Real.Gamma a) x := by
  have hc : ContinuousAt (gammaDensity a) x := by
    unfold gammaDensity
    exact (continuousAt_id.rpow_const (Or.inl hx.ne')).mul (by fun_prop)
  have hm : StronglyMeasurable (gammaDensity a) := by
    unfold gammaDensity
    apply Measurable.stronglyMeasurable
    fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (gamma_integrable a 0 x ha)
    hm.stronglyMeasurableAtFilter hc).div_const _

theorem gamma_density_derivative (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (gammaDensity a) (gammaDensity a x*((a-1)/x-1)) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := a-1) (Or.inl hx.ne')
  have h2 := (hasDerivAt_neg x).exp
  have hd := h1.mul h2
  convert hd using 1
  · rfl
  · unfold gammaDensity
    rw [Real.rpow_sub hx (a-1) 1,Real.rpow_one]
    ring

theorem gamma_p_x_second_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (deriv (gammaP a)) (gammaDensity a x*((a-1)/x-1)/Real.Gamma a) x := by
  have he : (fun t => gammaDensity a t/Real.Gamma a) =ᶠ[𝓝 x] deriv (gammaP a) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (gamma_p_x_derivative a t ha ht).deriv.symm
  exact ((gamma_density_derivative a x hx).div_const _).congr_of_eventuallyEq he.symm

theorem gamma_q_x_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (gammaQ a) (-(gammaDensity a x/Real.Gamma a)) x :=
  (gamma_p_x_derivative a x ha hx).const_sub 1

theorem gamma_q_x_second_derivative (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (deriv (gammaQ a)) (-(gammaDensity a x*((a-1)/x-1)/Real.Gamma a)) x := by
  have he : (fun t => -(gammaDensity a t/Real.Gamma a)) =ᶠ[𝓝 x] deriv (gammaQ a) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (gamma_q_x_derivative a t ha ht).deriv.symm
  exact (((gamma_density_derivative a x hx).div_const _).neg).congr_of_eventuallyEq he.symm

end AxiomADResearch.IncompleteGammaCertificates
