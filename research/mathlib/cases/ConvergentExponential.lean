import AdaptiveCertificates
import Mathlib.Topology.Algebra.Order.Floor

namespace AxiomADResearch.ConvergentExponential
open BinaryRangeReduction SpecialFunctionCertificate CertifiedBisection AdaptiveCertificates
open Filter Set
open scoped Topology
set_option maxHeartbeats 1500000

/-- A convergent family of exact rational enclosures, measured against the
    actual real value. No assumption of nesting is needed. -/
structure ConvergesTo (f : ℕ → Bounds) (x : ℝ) : Prop where
  sound : ∀ n, (f n).encloses x
  lo_limit : Tendsto (fun n => ((f n).lo:ℝ)) atTop (𝓝 x)
  hi_limit : Tendsto (fun n => ((f n).hi:ℝ)) atTop (𝓝 x)

theorem width_tends_zero (f : ℕ → Bounds) (x : ℝ) (h : ConvergesTo f x) :
    Tendsto (fun n => (width (f n):ℝ)) atTop (𝓝 0) := by
  simpa only [width,Rat.cast_sub,sub_self] using h.hi_limit.sub h.lo_limit

theorem width_eventual (f : ℕ → Bounds) (x : ℝ) (h : ConvergesTo f x)
    (tol : ℚ) (ht : 0 < tol) : ∀ᶠ n in atTop, width (f n) < tol := by
  have ht' : 0 < (tol:ℝ) := by exact_mod_cast ht
  filter_upwards [(width_tends_zero f x h).eventually (Iio_mem_nhds ht')] with n hn
  exact_mod_cast (show (width (f n):ℝ) < tol from hn)

theorem adaptive_family_eventual (f : ℕ → Bounds) (x : ℝ) (h : ConvergesTo f x)
    (tol : ℚ) (ht : 0 < tol) :
    ∃ budget n b, seek (some ∘ f) (narrow tol) budget = some (n,b) := by
  apply adaptive_complete _ x tol _ _ ht
  · intro n b hb
    simp at hb
    rw [← hb]
    exact h.sound n
  · intro e he
    obtain ⟨n,hn⟩ := (width_eventual f x h e he).exists
    exact ⟨n,f n,rfl,hn.le⟩

/-- Uniform Taylor remainder bound for every scaled rational input. -/
theorem small_radius_bound (x : ℚ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    (expRadius x n:ℝ) ≤ 2/(n.factorial:ℝ) := by
  have h : |(x:ℝ)| ≤ 1 := by exact_mod_cast hx
  have hp : |(x:ℝ)|^n ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg (x:ℝ)) h n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold expRadius
  push_cast
  calc
    _ ≤ 1 * (((n:ℝ)+1)/((n.factorial:ℝ)*(n:ℝ))) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ 2/(n.factorial:ℝ) := by
      rw [one_mul,div_le_div_iff₀ (mul_pos hf hn') hf]
      nlinarith [mul_nonneg hf.le (sub_nonneg.mpr hn1)]

theorem small_radius_limit (x : ℚ) (hx : |x| ≤ 1) :
    Tendsto (fun n : ℕ => (expRadius x (n+1):ℝ)) atTop (𝓝 0) := by
  have hp := (FloorSemiring.tendsto_pow_div_factorial_atTop (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  have hf : Tendsto (fun n : ℕ => 2/((n+1).factorial:ℝ)) atTop (𝓝 0) := by
    have hh := hp.const_mul (2:ℝ)
    simpa [Function.comp_def,div_eq_mul_inv] using hh
  apply squeeze_zero (fun n => by unfold expRadius; positivity) (fun n => small_radius_bound x hx (n+1) (by omega)) hf

theorem small_center_limit (x : ℚ) (hx : |x| ≤ 1) :
    Tendsto (fun n : ℕ => (expApprox x (n+1):ℝ)) atTop (𝓝 (Real.exp x)) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (small_radius_limit x hx) e he
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,abs_sub_comm]
  apply (exp_error x (n+1) hx (by omega)).trans_lt
  have hr := hN n hn
  rw [Real.dist_eq,sub_zero] at hr
  exact (le_abs_self _).trans_lt hr

def expSmall (x : ℚ) (n : ℕ) : Bounds :=
  ⟨max 0 (expApprox x (n+1)-expRadius x (n+1)), expApprox x (n+1)+expRadius x (n+1)⟩

theorem exp_small_sound (x : ℚ) (hx : |x| ≤ 1) (n : ℕ) :
    (expSmall x n).encloses (Real.exp x) := by
  have h := around_sound _ _ _ (exp_error x (n+1) hx (by omega))
  unfold Bounds.around Bounds.encloses at h
  dsimp at h
  push_cast at h
  unfold expSmall Bounds.encloses
  push_cast
  exact ⟨max_le (Real.exp_pos _).le h.1,h.2⟩

theorem exp_small_converges (x : ℚ) (hx : |x| ≤ 1) : ConvergesTo (expSmall x) (Real.exp x) := by
  have ha := small_center_limit x hx
  have hr := small_radius_limit x hx
  refine ⟨exp_small_sound x hx,?_,?_⟩
  · have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).max (ha.sub hr)
    simpa [expSmall,sub_zero,max_eq_right (Real.exp_pos _).le] using hh
  · simpa [expSmall,add_zero] using ha.add hr

def scaleCount (x : ℚ) : ℕ := ⌈|x|⌉₊+1

theorem scale_count_pos (x : ℚ) : 0 < scaleCount x := by unfold scaleCount; omega

theorem scaled_argument (x : ℚ) : |x/(scaleCount x:ℚ)| ≤ 1 := by
  have h : (0:ℚ) < scaleCount x := by exact_mod_cast scale_count_pos x
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
  unfold scaleCount
  push_cast
  linarith [Nat.le_ceil |x|]

theorem scaled_exp_identity (x : ℚ) :
    Real.exp (x:ℝ) = Real.exp ((x/(scaleCount x:ℚ):ℚ):ℝ)^scaleCount x := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  have hn : (scaleCount x:ℝ) ≠ 0 := by exact_mod_cast (scale_count_pos x).ne'
  field_simp

/-- Reference for *all* finite rationals, even outside binary64's finite
    exponential domain. This is intentionally not an efficient libm kernel. -/
def expScaled (x : ℚ) (n : ℕ) : Bounds :=
  let b := expSmall (x/(scaleCount x:ℚ)) n
  ⟨b.lo^scaleCount x,b.hi^scaleCount x⟩

theorem exp_scaled_sound (x : ℚ) (n : ℕ) : (expScaled x n).encloses (Real.exp x) := by
  let k := scaleCount x
  let y : ℚ := x/(k:ℚ)
  have hy : |y| ≤ 1 := scaled_argument x
  have h := exp_small_sound y hy n
  have hl : 0 ≤ ((expSmall y n).lo:ℝ) := by
    change 0 ≤ ((max 0 (expApprox y (n+1)-expRadius y (n+1)) : ℚ):ℝ)
    exact_mod_cast (le_max_left 0 (expApprox y (n+1)-expRadius y (n+1)))
  have he : Real.exp (x:ℝ) = Real.exp (y:ℝ)^k := scaled_exp_identity x
  rw [he]
  change (((expSmall y n).lo^k:ℚ):ℝ) ≤ Real.exp (y:ℝ)^k ∧ Real.exp (y:ℝ)^k ≤ (((expSmall y n).hi^k:ℚ):ℝ)
  rw [Rat.cast_pow,Rat.cast_pow]
  exact ⟨pow_le_pow_left₀ hl h.1 k,pow_le_pow_left₀ (Real.exp_pos (y:ℝ)).le h.2 k⟩

theorem exp_scaled_converges (x : ℚ) : ConvergesTo (expScaled x) (Real.exp x) := by
  have h := exp_small_converges _ (scaled_argument x)
  refine ⟨exp_scaled_sound x,?_,?_⟩
  · rw [scaled_exp_identity x]
    simpa [expScaled] using h.lo_limit.pow (scaleCount x)
  · rw [scaled_exp_identity x]
    simpa [expScaled] using h.hi_limit.pow (scaleCount x)

def expAdaptive (x tol : ℚ) (budget : ℕ) : Option (ℕ × Bounds) :=
  seek (some ∘ expScaled x) (narrow tol) budget

theorem exp_adaptive_sound (x tol : ℚ) (budget n : ℕ) (b : Bounds)
    (h : expAdaptive x tol budget = some (n,b)) :
    b.encloses (Real.exp x) ∧ |(center b:ℝ)-Real.exp x| ≤ (tol:ℝ)/2 := by
  apply adaptive_sound (some ∘ expScaled x) _ tol _ budget n b h
  intro k c hc
  simp at hc
  rw [← hc]
  exact exp_scaled_sound _ _

theorem exp_adaptive_eventual (x tol : ℚ) (ht : 0 < tol) :
    ∃ budget n b, expAdaptive x tol budget = some (n,b) :=
  adaptive_family_eventual _ _ (exp_scaled_converges x) tol ht

end AxiomADResearch.ConvergentExponential
