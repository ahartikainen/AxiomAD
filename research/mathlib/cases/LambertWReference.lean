import InverseBrackets
import FixedIntegerPowerJets

namespace AxiomADResearch.LambertWReference
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open ScalarJetAlgebra ScalarJetPrimitives FixedIntegerPowerJets
open AdaptiveCertificates ConvergentExponential CertifiedInverseSearch InverseBrackets
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def forward (w : ℝ) : ℝ := w*Real.exp w
noncomputable def slope (w : ℝ) : ℝ := Real.exp w*(1+w)
noncomputable def curvature (w : ℝ) : ℝ := Real.exp w*(2+w)

theorem forward_derivative (w : ℝ) : HasDerivAt forward (slope w) w := by
  convert (hasDerivAt_id w).fun_mul (Real.hasDerivAt_exp w) using 1
  · rfl
  · unfold slope
    simp only [id_eq]
    ring

theorem slope_derivative (w : ℝ) : HasDerivAt slope (curvature w) w := by
  convert (Real.hasDerivAt_exp w).fun_mul ((hasDerivAt_id w).const_add 1) using 1
  · rfl
  · unfold curvature
    simp only [id_eq]
    ring

theorem forward_continuous : Continuous forward := continuous_iff_continuousAt.mpr fun w => (forward_derivative w).continuousAt

theorem forward_increasing : StrictMonoOn forward (Ici (-1:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (-1:ℝ)) forward_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(forward_derivative x).deriv]
  unfold slope
  exact mul_pos (Real.exp_pos _) (by change -1 < x at hx; linarith)

theorem forward_decreasing : StrictAntiOn forward (Iic (-1:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic (-1:ℝ)) forward_continuous.continuousOn
  intro x hx
  rw [interior_Iic] at hx
  rw [(forward_derivative x).deriv]
  unfold slope
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by change x < -1 at hx; linarith)

theorem branch_value : forward (-1) = -Real.exp (-1) := by simp [forward]

theorem principal_exists (p : ℝ) (hp : forward (-1) ≤ p) : ∃ w ∈ Ici (-1:ℝ), forward w = p := by
  let u := max 1 p
  have hu : 1 ≤ u := le_max_left _ _
  have huv : p ≤ forward u := by
    unfold forward
    calc
      p ≤ u := le_max_right _ _
      _ = u*1 := by ring
      _ ≤ u*Real.exp u := mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by linarith)
  obtain ⟨w,hw,hv⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ u by linarith)
    forward_continuous.continuousOn ⟨hp,huv⟩
  exact ⟨w,hw.1,hv⟩

theorem forward_negative_limit : Tendsto (fun n : ℕ => forward (-(n:ℝ))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hn := h.neg
  simpa [Function.comp_def,forward,neg_mul] using hn

theorem lower_exists (p : ℝ) (hp : forward (-1) ≤ p) (h0 : p < 0) :
    ∃ w ∈ Iic (-1:ℝ), forward w = p := by
  obtain ⟨n,hn,hv⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (forward_negative_limit.eventually (Ioi_mem_nhds h0))).exists
  have hnr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' (show -(n:ℝ) ≤ -1 by linarith)
    forward_continuous.continuousOn ⟨hp,hv.le⟩
  exact ⟨w,hw.2,he⟩

/-- False selects W0, true selects W_{-1}. The checker accepts only the
    smooth interior. Both mathematical branches meet at w=-1. -/
def branchSet (lower : Bool) : Set ℝ := if lower then Iic (-1) else Ici (-1)
def valid (lower : Bool) (p : ℝ) : Prop := forward (-1) < p ∧ (lower = true → p < 0)

noncomputable def signed (lower : Bool) (p : ℝ) : ℝ := if lower then -p else p

theorem branch_mono (lower : Bool) : StrictMonoOn (signed lower ∘ forward) (branchSet lower) := by
  cases lower
  · simpa [signed,branchSet,Function.comp_def] using forward_increasing
  · intro x hx y hy hxy
    change x ≤ -1 at hx
    change y ≤ -1 at hy
    have h := forward_decreasing hx hy hxy
    simpa [signed,Function.comp_def] using neg_lt_neg h

theorem branch_exists (lower : Bool) (p : ℝ) (hp : valid lower p) :
    ∃ w ∈ branchSet lower, forward w = p := by
  cases lower
  · exact principal_exists p hp.1.le
  · exact lower_exists p hp.1.le (hp.2 rfl)

theorem branch_unique (lower : Bool) (x y : ℝ) (hx : x ∈ branchSet lower) (hy : y ∈ branchSet lower)
    (he : forward x = forward y) : x = y := by
  apply (branch_mono lower).injOn hx hy
  exact congrArg (signed lower) he

noncomputable def W (lower : Bool) (p : ℝ) : ℝ := by
  classical
  exact if h : valid lower p then Classical.choose (branch_exists lower p h) else -1

theorem W_spec (lower : Bool) (p : ℝ) (hp : valid lower p) :
    W lower p ∈ branchSet lower ∧ forward (W lower p) = p := by
  unfold W
  rw [dite_eq_left hp]
  exact Classical.choose_spec (branch_exists lower p hp)

theorem W_interior (lower : Bool) (p : ℝ) (hp : valid lower p) :
    if lower then W lower p < -1 else -1 < W lower p := by
  obtain ⟨hb,hf⟩ := W_spec lower p hp
  have hn : W lower p ≠ -1 := by
    intro h
    rw [h] at hf
    exact hp.1.ne hf
  cases lower
  · exact lt_of_le_of_ne (show -1 ≤ W false p from hb) hn.symm
  · exact lt_of_le_of_ne (show W true p ≤ -1 from hb) hn

theorem valid_eventually (lower : Bool) (p : ℝ) (hp : valid lower p) : ∀ᶠ q in 𝓝 p, valid lower q := by
  cases lower
  · filter_upwards [Ioi_mem_nhds hp.1] with q hq
    exact ⟨hq,by simp⟩
  · filter_upwards [Ioi_mem_nhds hp.1,Iio_mem_nhds (hp.2 rfl)] with q hq h0
    exact ⟨hq,fun _ => h0⟩

theorem W_continuous (lower : Bool) (p : ℝ) (hp : valid lower p) : ContinuousAt (W lower) p := by
  rw [Metric.continuousAt_iff]
  intro e he
  let w := W lower p
  have hspec := W_spec lower p hp
  have hinter := W_interior lower p hp
  have hne : w+1 ≠ 0 := by
    cases lower <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hinter <;> change _ at hinter <;> dsimp [w] <;> linarith
  let r := min (e/2) (|w+1|/2)
  have hr : 0 < r := lt_min (by positivity) (div_pos (abs_pos.mpr hne) (by norm_num))
  have hre : r ≤ e/2 := min_le_left _ _
  have hrd : r ≤ |w+1|/2 := min_le_right _ _
  have hl : w-r ∈ branchSet lower := by
    cases lower
    · change -1 ≤ w-r
      change -1 < w at hinter
      rw [abs_of_pos (by linarith : 0 < w+1)] at hrd
      linarith
    · change w-r ≤ -1
      change w < -1 at hinter
      linarith
  have hu : w+r ∈ branchSet lower := by
    cases lower
    · change -1 ≤ w+r
      change -1 < w at hinter
      linarith
    · change w+r ≤ -1
      change w < -1 at hinter
      rw [abs_of_neg (by linarith : w+1 < 0)] at hrd
      linarith
  let g := signed lower ∘ forward
  have hwm : w ∈ branchSet lower := hspec.1
  have hgw : g w = signed lower p := congrArg (signed lower) hspec.2
  have hgl := branch_mono lower hl hwm (show w-r < w by linarith)
  have hgu := branch_mono lower hwm hu (show w < w+r by linarith)
  let gap := if lower then -p else 1
  have hgap : 0 < gap := by
    cases lower
    · norm_num [gap]
    · simpa [gap] using hp.2 rfl
  let d := min (min (p-forward (-1)) gap) (min (g w-g (w-r)) (g (w+r)-g w))
  have hd : 0 < d := lt_min (lt_min (by linarith [hp.1]) hgap)
    (lt_min (sub_pos.mpr hgl) (sub_pos.mpr hgu))
  refine ⟨d,hd,?_⟩
  intro q hq
  rw [Real.dist_eq,abs_lt] at hq
  have hdl : d ≤ p-forward (-1) := (min_le_left _ _).trans (min_le_left _ _)
  have hdu : d ≤ gap := (min_le_left _ _).trans (min_le_right _ _)
  have hdl' : d ≤ g w-g (w-r) := (min_le_right _ _).trans (min_le_left _ _)
  have hdu' : d ≤ g (w+r)-g w := (min_le_right _ _).trans (min_le_right _ _)
  have hqv : valid lower q := by
    refine ⟨by linarith,?_⟩
    intro heq
    subst lower
    change d ≤ -p at hdu
    linarith
  obtain ⟨hb,hf⟩ := W_spec lower q hqv
  have hgq : g (W lower q) = signed lower q := congrArg (signed lower) hf
  have hqdist : -d < signed lower q-signed lower p ∧ signed lower q-signed lower p < d := by
    cases lower <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith [hq.1,hq.2]
  have hwl : w-r < W lower q := (branch_mono lower).lt_iff_lt hl hb |>.mp (by change g (w-r) < g (W lower q); rw [hgq, hgw] at *; linarith [hqdist.1])
  have hwu : W lower q < w+r := (branch_mono lower).lt_iff_lt hb hu |>.mp (by change g (W lower q) < g (w+r); rw [hgq, hgw] at *; linarith [hqdist.2])
  rw [Real.dist_eq,abs_lt]
  change -e < W lower q-w ∧ W lower q-w < e
  constructor <;> linarith

theorem W_slope_nonzero (lower : Bool) (p : ℝ) (hp : valid lower p) : slope (W lower p) ≠ 0 := by
  unfold slope
  apply mul_ne_zero (Real.exp_pos _).ne'
  have hi := W_interior lower p hp
  cases lower <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hi <;> linarith

theorem W_derivative (lower : Bool) (p : ℝ) (hp : valid lower p) :
    HasDerivAt (W lower) (slope (W lower p))⁻¹ p := by
  apply HasDerivAt.of_local_left_inverse (W_continuous lower p hp) (forward_derivative _) (W_slope_nonzero lower p hp)
  exact (valid_eventually lower p hp).mono fun q hq => (W_spec lower q hq).2

theorem W_second (lower : Bool) (p : ℝ) (hp : valid lower p) :
    HasDerivAt (deriv (W lower)) (-curvature (W lower p)/(slope (W lower p))^3) p := by
  have he := ((slope_derivative (W lower p)).comp p (W_derivative lower p hp)).inv (W_slope_nonzero lower p hp)
  have hfield : (fun q => (slope (W lower q))⁻¹) =ᶠ[𝓝 p] deriv (W lower) :=
    (valid_eventually lower p hp).mono fun q hq => (W_derivative lower q hq).deriv.symm
  convert he.congr_of_eventuallyEq hfield.symm using 1
  dsimp [Function.comp_def]
  field_simp [W_slope_nonzero lower p hp]

noncomputable def WExact (lower : Bool) (p : ℝ) : ScalarJet ℝ :=
  ⟨W lower p,(slope (W lower p))⁻¹,-curvature (W lower p)/(slope (W lower p))^3⟩

theorem W_jet (lower : Bool) (p : ℝ) (hp : valid lower p) : IsJet (W lower) p (WExact lower p) :=
  ⟨rfl,W_derivative lower p hp,W_second lower p hp,
    (valid_eventually lower p hp).mono fun q hq => (W_derivative lower q hq).differentiableAt⟩

end AxiomADResearch.LambertWReference
