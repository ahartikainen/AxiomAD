module
public import AdaptiveInverse
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

namespace AxiomADResearch.GaussianInverseJets
open Filter Set RationalQuadrature IntervalConvergence GaussianAdaptive AdaptiveInverse
open scoped Topology
set_option maxHeartbeats 800000

/-- The mathematical inverse of the actual integral-defined Gaussian CDF.
Outside the interior domain the totalized reference is not admitted. -/
noncomputable def quantile (b p : ℝ) : ℝ :=
  if h : 0 < b ∧ 0 < p ∧ p < 1 then
    Classical.choose (quantile_exists_unique b p h.1 h.2.1 h.2.2).exists
  else 0

theorem quantile_spec (b p : ℝ) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    cdf b (quantile b p) = p := by
  unfold quantile
  rw [dite_eq_left ⟨hb,hp,h1⟩]
  exact Classical.choose_spec (quantile_exists_unique b p hb hp h1).exists

theorem quantile_continuous (b p : ℝ) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    ContinuousAt (quantile b) p := by
  rw [Metric.continuousAt_iff]
  intro e he
  let z := quantile b p
  have hz : cdf b z = p := quantile_spec b p hb hp h1
  have hl : cdf b (z-e) < p := by rw [← hz]; exact cdf_strict_mono b hb (by linarith)
  have hu : p < cdf b (z+e) := by rw [← hz]; exact cdf_strict_mono b hb (by linarith)
  let d := min (min p (1-p)) (min (p-cdf b (z-e)) (cdf b (z+e)-p))
  have hd : 0 < d := by dsimp [d]; exact lt_min (lt_min hp (by linarith)) (lt_min (by linarith) (by linarith))
  refine ⟨d,hd,?_⟩
  intro q hq
  rw [Real.dist_eq,abs_lt] at hq
  have hdp : d ≤ p := (min_le_left _ _).trans (min_le_left _ _)
  have hd1 : d ≤ 1-p := (min_le_left _ _).trans (min_le_right _ _)
  have hdl : d ≤ p-cdf b (z-e) := (min_le_right _ _).trans (min_le_left _ _)
  have hdu : d ≤ cdf b (z+e)-p := (min_le_right _ _).trans (min_le_right _ _)
  have hqspec := quantile_spec b q hb (by linarith) (by linarith)
  have hqlo : z-e < quantile b q := (cdf_strict_mono b hb).lt_iff_lt.mp (by rw [hqspec]; linarith)
  have hqhi : quantile b q < z+e := (cdf_strict_mono b hb).lt_iff_lt.mp (by rw [hqspec]; linarith)
  rw [Real.dist_eq,abs_lt]
  change -e < quantile b q-z ∧ quantile b q-z < e
  constructor <;> linarith

noncomputable def slope (b z : ℝ) : ℝ := Real.sqrt (Real.pi/b)*Real.exp (b*z^2)
noncomputable def curvature (b z : ℝ) : ℝ := 2*b*z*(slope b z)^2

theorem slope_positive (b z : ℝ) (hb : 0 < b) : 0 < slope b z := by
  unfold slope
  positivity

theorem slope_inverse (b z : ℝ) (_hb : 0 < b) :
    (density b z/Real.sqrt (Real.pi/b))⁻¹ = slope b z := by
  unfold density slope
  rw [show -b*z^2 = -(b*z^2) by ring,Real.exp_neg,inv_div,div_inv_eq_mul]

theorem quantile_derivative (b p : ℝ) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    HasDerivAt (quantile b) (slope b (quantile b p)) p := by
  rw [← slope_inverse b _ hb]
  apply HasDerivAt.of_local_left_inverse (quantile_continuous b p hb hp h1)
    (cdf_derivative b _ hb) (by unfold density; positivity)
  filter_upwards [Ioo_mem_nhds hp h1] with q hq
  exact quantile_spec b q hb hq.1 hq.2

theorem slope_derivative (b z : ℝ) : HasDerivAt (slope b) (2*b*z*slope b z) z := by
  have h := ((((hasDerivAt_id z).pow 2).const_mul b).exp).const_mul (Real.sqrt (Real.pi/b))
  convert h using 1
  · rfl
  · unfold slope
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat]
    ring

theorem quantile_second (b p : ℝ) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) :
    HasDerivAt (deriv (quantile b)) (curvature b (quantile b p)) p := by
  have h := (slope_derivative b (quantile b p)).comp p (quantile_derivative b p hb hp h1)
  have he : (fun q => slope b (quantile b q)) =ᶠ[𝓝 p] deriv (quantile b) := by
    filter_upwards [Ioo_mem_nhds hp h1] with q hq
    exact (quantile_derivative b q hb hq.1 hq.2).deriv.symm
  have hd : HasDerivAt (fun q => slope b (quantile b q)) (curvature b (quantile b p)) p := by
    apply h.congr_deriv
    unfold curvature
    ring
  exact hd.congr_of_eventuallyEq he.symm

noncomputable def erfcInv (p : ℝ) : ℝ := quantile 1 (1-p/2)

theorem erfc_inv_spec (p : ℝ) (hp : 0 < p) (h2 : p < 2) : erfc (erfcInv p) = p := by
  unfold erfc erfcInv
  rw [quantile_spec 1 (1-p/2) (by norm_num) (by linarith) (by linarith)]
  ring

theorem erfc_inv_derivative (p : ℝ) (hp : 0 < p) (h2 : p < 2) :
    HasDerivAt erfcInv (-(1/2)*slope 1 (erfcInv p)) p := by
  have h := (quantile_derivative 1 (1-p/2) (by norm_num) (by linarith) (by linarith)).comp p
    (((hasDerivAt_id p).div_const 2).const_sub 1)
  convert h using 1
  · rfl
  · unfold erfcInv
    ring

theorem erfc_inv_second (p : ℝ) (hp : 0 < p) (h2 : p < 2) :
    HasDerivAt (deriv erfcInv) ((1/4)*curvature 1 (erfcInv p)) p := by
  have h := ((slope_derivative 1 (erfcInv p)).comp p (erfc_inv_derivative p hp h2)).const_mul (-(1/2))
  have he : (fun q => -(1/2)*slope 1 (erfcInv q)) =ᶠ[𝓝 p] deriv erfcInv := by
    filter_upwards [Ioo_mem_nhds hp h2] with q hq
    exact (erfc_inv_derivative q hq.1 hq.2).deriv.symm
  have hd : HasDerivAt (fun q => -(1/2)*slope 1 (erfcInv q)) ((1/4)*curvature 1 (erfcInv p)) p := by
    apply h.congr_deriv
    unfold curvature
    ring
  exact hd.congr_of_eventuallyEq he.symm

/-- Enclose derivatives from a certified root bracket. No reciprocal of an
underflow-prone density is needed. -/
def slopeBox (b : ℚ) (z : Interval) (n : ℕ) : Interval :=
  product (normalizerBox b n) (expInterval (scale b (square z)) n)

def curvatureBox (b : ℚ) (z : Interval) (n : ℕ) : Interval :=
  scale (2*b) (product z (square (slopeBox b z n)))

theorem slope_box_sound (b : ℚ) (z : Interval) (x : ℝ) (hx : Encloses z x) (hb : 0 < b) (n : ℕ) :
    Encloses (slopeBox b z n) (slope b x) :=
  product_sound _ _ _ _ (normalizer_sound b n hb)
    (exp_interval_sound _ n _ (scale_sound b _ _ (square_sound z x hx)))

theorem curvature_box_sound (b : ℚ) (z : Interval) (x : ℝ) (hx : Encloses z x) (hb : 0 < b) (n : ℕ) :
    Encloses (curvatureBox b z n) (curvature b x) := by
  have h := scale_sound (2*b) _ _ (product_sound _ _ _ _ hx (square_sound _ _ (slope_box_sound b z x hx hb n)))
  convert h using 1 <;> try rfl
  unfold curvature
  push_cast
  ring

theorem slope_box_tight (b : ℚ) (z : ℕ → Interval) (x : ℝ) (hb : 0 < b) (hz : Tight atTop z x) :
    Tight atTop (fun n => slopeBox b (z n) n) (slope b x) := by
  exact product_tight atTop _ _ _ _ (normalizer_tight b hb)
    (AdaptiveGrid.exp_interval_tight atTop _ id _ (scale_tight atTop b _ _ (square_tight atTop _ _ hz)) tendsto_id)

theorem curvature_box_tight (b : ℚ) (z : ℕ → Interval) (x : ℝ) (hb : 0 < b) (hz : Tight atTop z x) :
    Tight atTop (fun n => curvatureBox b (z n) n) (curvature b x) := by
  have h := scale_tight atTop (2*b) _ _ (product_tight atTop _ _ _ _ hz
    (square_tight atTop _ _ (slope_box_tight b z x hb hz)))
  convert h using 1 <;> try rfl
  unfold curvature
  push_cast
  ring

end AxiomADResearch.GaussianInverseJets
