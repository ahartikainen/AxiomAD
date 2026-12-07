import TrigRangeCertificates
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons

namespace AxiomADResearch.GaussianTailCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates TrigRangeCertificates
open Real Set MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 500000

noncomputable def kernel (c d t : ℝ) : ℝ := Real.exp (-c*t-d*t^2)
noncomputable def shiftedIntegral (c d : ℝ) : ℝ := ∫ t in Ioi 0, kernel c d t

theorem kernel_integrable (c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) :
    IntegrableOn (kernel c d) (Ioi 0) := by
  unfold IntegrableOn
  have hi : Integrable (fun x : ℝ => Real.exp (-d*x^2)) (volume.restrict (Ioi (0 : ℝ))) := (integrable_exp_neg_mul_sq hd).integrableOn
  refine hi.mono' ?_ ?_
  · exact (by unfold kernel; fun_prop : Continuous (kernel c d)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
    unfold kernel
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have ht' : 0 ≤ t := (show 0 < t from ht).le
    linarith only [mul_nonneg hc ht']

theorem kernel_antitone (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    AntitoneOn (kernel c d) (Ici 0) := by
  intro x hx y hy hxy
  unfold kernel
  apply Real.exp_le_exp.mpr
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hsq : x^2 ≤ y^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx' hy')]
  linarith only [mul_le_mul_of_nonneg_left hxy hc, mul_le_mul_of_nonneg_left hsq hd]

theorem shifted_grid_bounds (c d : ℝ) (n : ℕ) (hc : 0 ≤ c) (hd : 0 < d) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, kernel c d (↑i+1)) ≤ shiftedIntegral c d ∧
    shiftedIntegral c d ≤ (∑ i ∈ Finset.range n, kernel c d i) +
      Real.exp (-(c+d*n)*n)/(c+d*n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi := kernel_integrable c d hc hd
  have hanti : AntitoneOn (kernel c d) (Icc 0 (0+(n : ℝ))) :=
    (kernel_antitone c d hc hd.le).mono Icc_subset_Ici_self
  have hl := hanti.sum_le_integral
  have hu := hanti.integral_le_sum
  simp only [zero_add,Nat.cast_add,Nat.cast_one] at hl hu
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hi hn'.le
  have hA : 0 < c+d*(n : ℝ) := add_pos_of_nonneg_of_pos hc (mul_pos hd hn')
  have hit : IntegrableOn (kernel c d) (Ioi (n : ℝ)) := hi.mono_set (Ioi_subset_Ioi hn'.le)
  have htail0 : 0 ≤ ∫ t in Ioi (n : ℝ), kernel c d t :=
    setIntegral_nonneg measurableSet_Ioi (fun _ _ => (Real.exp_pos _).le)
  have htail : (∫ t in Ioi (n : ℝ), kernel c d t) ≤ Real.exp (-(c+d*n)*n)/(c+d*n) := by
    have hm := setIntegral_mono_on hit (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hA) (n : ℝ)) measurableSet_Ioi
      (fun t ht => show kernel c d t ≤ Real.exp (-(c+d*n)*t) from by
        unfold kernel
        apply Real.exp_le_exp.mpr
        have ht' : (n : ℝ) ≤ t := (show (n : ℝ) < t from ht).le
        have hprod := mul_nonneg (sub_nonneg.mpr ht') (mul_nonneg hd.le (hn'.le.trans ht'))
        nlinarith only [hprod])
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hA)] at hm
    simpa only [div_neg,neg_div,neg_neg] using hm
  unfold shiftedIntegral
  exact ⟨by linarith only [hl,hsplit,htail0],by linarith only [hu,hsplit,htail]⟩

/-- The nonnegative integrand is monotone. Unit-spaced sums enclose its
    integral; scaling the integration variable makes the mesh adjustable. -/
def gridSum (c d : ℚ) (start : ℕ) : ℕ → ℕ → Option Bounds
  | 0, _ => some ⟨0,0⟩
  | n+1, order => do
    let a ← gridSum c d start n order
    let b ← expFull (-c*(start+n)-d*(start+n)^2) order
    pure (add a b)

theorem grid_sum_sound (c d : ℚ) (start n order : ℕ) (b : Bounds)
    (h : gridSum c d start n order = some b) :
    b.encloses (∑ i ∈ Finset.range n, kernel c d (↑start+↑i)) := by
  induction n generalizing b with
  | zero =>
    simp [gridSum] at h
    subst b
    norm_num [Bounds.encloses]
  | succ n ih =>
    simp only [gridSum] at h
    cases ha : gridSum c d start n order <;> simp [ha] at h
    next a =>
      cases hb : expFull (-(c*(start+n))-d*(start+n)^2) order <;> simp [hb] at h
      next v =>
        subst b
        rw [Finset.sum_range_succ]
        apply add_sound _ _ _ _ (ih _ ha)
        have hv := exp_full_sound _ _ _ hb
        push_cast at hv
        simpa only [kernel,neg_mul] using hv

theorem shifted_scale (c d h : ℝ) (hh : 0 < h) :
    shiftedIntegral c d = h*shiftedIntegral (c*h) (d*h^2) := by
  have hscale := integral_comp_mul_left_Ioi' (kernel c d) 0 hh
  simp only [smul_eq_mul,mul_zero] at hscale
  have hkernel : (∫ x in Ioi (0 : ℝ), kernel c d (h*x)) = shiftedIntegral (c*h) (d*h^2) := by
    unfold shiftedIntegral
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    unfold kernel
    exact congrArg Real.exp (by ring)
  rw [hkernel] at hscale
  exact hscale.symm

/-- Shifted tail integral without multiplying by an underflow-prone prefactor. -/
def shiftedFull (c d h : ℚ) (n order : ℕ) : Option Bounds :=
  if 0 ≤ c ∧ 0 < d ∧ 0 < h ∧ 0 < n then do
    let C := c*h
    let D := d*h^2
    let a ← gridSum C D 1 n order
    let b ← gridSum C D 0 n order
    let A := C+D*n
    let t ← expFull (-A*n) order
    pure (scale ⟨a.lo,b.hi+t.hi/A⟩ h)
  else none

theorem shifted_full_sound (c d h : ℚ) (n order : ℕ) (v : Bounds)
    (hv : shiftedFull c d h n order = some v) : v.encloses (shiftedIntegral c d) := by
  unfold shiftedFull at hv
  split at hv
  next hs =>
    obtain ⟨hc,hd,hh,hn⟩ := hs
    dsimp only at hv
    cases ha : gridSum (c*h) (d*h^2) 1 n order <;> simp [ha] at hv
    next a =>
      cases hb : gridSum (c*h) (d*h^2) 0 n order <;> simp [hb] at hv
      next b =>
        cases ht : expFull ((-(d*h^2*n)+ -(c*h))*n) order <;> simp [ht] at hv
        next t =>
          subst v
          have hcr : 0 ≤ (c : ℝ) := by exact_mod_cast hc
          have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
          have hhr : 0 < (h : ℝ) := by exact_mod_cast hh
          have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
          have hA : 0 < (c:ℝ)*h+d*h^2*n := by positivity
          have hg := shifted_grid_bounds ((c:ℝ)*h) ((d:ℝ)*h^2) n (mul_nonneg hcr hhr.le) (by positivity) hn
          have hal := (grid_sum_sound _ _ _ _ _ _ ha).1
          have hbu := (grid_sum_sound _ _ _ _ _ _ hb).2
          have htu := (exp_full_sound _ _ _ ht).2
          push_cast at hal hbu htu
          simp only [zero_add] at hbu
          simp only [add_comm (1 : ℝ)] at hal
          have htu' : (t.hi : ℝ) ≥ Real.exp (-((c:ℝ)*h+d*h^2*n)*n) := by
            rw [show -((c:ℝ)*h+d*h^2*n)*n = (-(d*h^2*n)+ -(c*h))*n by ring]
            exact htu
          have he : (⟨a.lo,b.hi+t.hi/(c*h+d*h^2*n)⟩ : Bounds).encloses
              (shiftedIntegral ((c:ℝ)*h) ((d:ℝ)*h^2)) := by
            unfold Bounds.encloses
            push_cast
            exact ⟨hal.trans hg.1,hg.2.trans (add_le_add hbu (div_le_div_of_nonneg_right htu' hA.le))⟩
          rw [shifted_scale c d h hhr]
          exact scale_sound _ _ _ he
  next _ => contradiction


/-- Tail translation factors out the potentially tiny exponential exactly. -/
theorem gaussian_tail_translate (b a : ℝ) :
    (∫ t in Ioi a, Real.exp (-b*t^2)) = Real.exp (-b*a^2)*shiftedIntegral (2*b*a) b := by
  have hmp := (measurePreserving_add_right volume a).restrict_preimage (measurableSet_Ioi (a := a))
  have he := hmp.integral_comp (MeasurableEquiv.addRight a).measurableEmbedding (fun t : ℝ => Real.exp (-b*t^2))
  have hs : (fun t : ℝ => t+a) ⁻¹' Ioi a = Ioi 0 := by ext t; simp
  change (∫ t in (fun t : ℝ => t+a) ⁻¹' Ioi a, Real.exp (-b*(t+a)^2)) = _ at he
  rw [hs] at he
  rw [← he]
  unfold shiftedIntegral
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  unfold kernel
  dsimp only
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

theorem shifted_positive (c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) : 0 < shiftedIntegral c d := by
  have h := (shifted_grid_bounds c d 1 hc hd (by decide)).1
  simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,zero_add] at h
  exact (Real.exp_pos _).trans_le h

noncomputable def gaussianTail (b a : ℝ) : ℝ :=
  (∫ t in Ioi a, Real.exp (-b*t^2))/Real.sqrt (Real.pi/b)

theorem gaussian_log_tail (b a : ℝ) (hb : 0 < b) (ha : 0 ≤ a) :
    Real.log (gaussianTail b a) = -b*a^2 + Real.log (shiftedIntegral (2*b*a) b) - Real.log (Real.pi/b)/2 := by
  have hJ := shifted_positive (2*b*a) b (by positivity) hb
  have hp : 0 < Real.pi/b := div_pos Real.pi_pos hb
  unfold gaussianTail
  rw [gaussian_tail_translate,Real.log_div (mul_pos (Real.exp_pos _) hJ).ne' (Real.sqrt_pos.2 hp).ne',
    Real.log_mul (Real.exp_pos _).ne' hJ.ne',Real.log_exp,Real.log_sqrt hp.le]

/-- The probability's logarithm is computed before exponentiation. In
    particular, x=-40 need not materialize exp(-800) as a binary64 value. -/
def logTailFull (b a h : ℚ) (n p order : ℕ) : Option Bounds :=
  if 0 < b ∧ 0 ≤ a then do
    let j ← shiftedFull (2*b*a) b h n order
    let l ← logInterval j order
    let q ← logInterval (scale (piBounds p) (1/b)) order
    pure (shift (add l (scale q (-1/2))) (-b*a^2))
  else none

theorem log_tail_full_sound (b a h : ℚ) (n p order : ℕ) (v : Bounds)
    (hv : logTailFull b a h n p order = some v) : v.encloses (Real.log (gaussianTail b a)) := by
  unfold logTailFull at hv
  split at hv
  next hs =>
    cases hj : shiftedFull (2*b*a) b h n order <;> simp [hj] at hv
    next j =>
      cases hl : logInterval j order <;> simp [hl] at hv
      next l =>
        cases hq : logInterval (scale (piBounds p) b⁻¹) order <;> simp [hq] at hv
        next q =>
          subst v
          have hb : 0 < (b : ℝ) := by exact_mod_cast hs.1
          have ha : 0 ≤ (a : ℝ) := by exact_mod_cast hs.2
          have he := shifted_full_sound _ _ _ _ _ _ hj
          push_cast at he
          have hle := log_interval_sound _ _ _ _ he hl
          have hpe := scale_sound _ b⁻¹ _ (pi_bounds_sound p)
          push_cast at hpe
          rw [mul_comm,← div_eq_mul_inv] at hpe
          have hqe := log_interval_sound _ _ _ _ hpe hq
          have hve := shift_sound _ (-b*a^2) _ (add_sound _ _ _ _ hle (scale_sound _ (-1/2) _ hqe))
          push_cast at hve
          rw [gaussian_log_tail b a hb ha]
          convert hve using 1 <;> ring
  next _ => contradiction

end AxiomADResearch.GaussianTailCertificates
