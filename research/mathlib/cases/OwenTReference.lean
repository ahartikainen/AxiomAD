module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Tactic

@[expose] public noncomputable section

namespace AxiomADResearch.OwenTReference
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 600000

def kernel (h t : ℝ) : ℝ := Real.exp (-h^2*(1+t^2)/2)/(1+t^2)

def value (h a : ℝ) : ℝ := (∫ t in 0..a, kernel h t)/(2*Real.pi)

def dhKernel (h t : ℝ) : ℝ := -h*Real.exp (-h^2*(1+t^2)/2)
def dhhKernel (h t : ℝ) : ℝ := (h^2*(1+t^2)-1)*Real.exp (-h^2*(1+t^2)/2)
def daKernel (h t : ℝ) : ℝ := -t*(h^2+2/(1+t^2))*kernel h t

theorem kernel_nonneg (h t : ℝ) : 0 ≤ kernel h t := by unfold kernel; positivity

theorem kernel_le_one (h t : ℝ) : kernel h t ≤ 1 := by
  unfold kernel
  rw [div_le_iff₀ (by positivity)]
  have he : Real.exp (-h^2*(1+t^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg t)])
  linarith [sq_nonneg t]

theorem kernel_even_h (h t : ℝ) : kernel (-h) t = kernel h t := by simp [kernel]

theorem kernel_even_t (h t : ℝ) : kernel h (-t) = kernel h t := by simp [kernel]

theorem kernel_continuous (h : ℝ) : Continuous (kernel h) := by
  unfold kernel
  fun_prop (disch := (intro; positivity))

theorem kernel_h_deriv (h t : ℝ) : HasDerivAt (fun x => kernel x t) (dhKernel h t) h := by
  have hd := (((((hasDerivAt_id h).pow 2).neg.mul_const (1+t^2)).div_const 2).exp).div_const (1+t^2)
  convert hd using 1
  · rfl
  · unfold dhKernel
    simp only [Pi.neg_apply,Pi.pow_apply,id_eq]
    have hn : (1+t^2:ℝ) ≠ 0 := by positivity
    field_simp [hn]
    ring

theorem kernel_hh_deriv (h t : ℝ) : HasDerivAt (fun x => dhKernel x t) (dhhKernel h t) h := by
  have hd := (hasDerivAt_id h).neg.mul (((((hasDerivAt_id h).pow 2).neg.mul_const (1+t^2)).div_const 2).exp)
  convert hd using 1
  · rfl
  · unfold dhhKernel
    simp only [Pi.neg_apply,Pi.pow_apply,id_eq]
    ring

theorem kernel_a_deriv (h t : ℝ) : HasDerivAt (kernel h) (daKernel h t) t := by
  have hd := ((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).pow 2))
  have he := ((hd.const_mul (-h^2)).div_const 2).exp
  have hn : (1+t^2:ℝ) ≠ 0 := by positivity
  have hf := he.div hd hn
  convert hf using 1
  · rfl
  · unfold daKernel kernel
    simp only [Pi.add_apply,Pi.pow_apply,id_eq]
    field_simp [hn]
    ring

theorem kernel_antitone (h : ℝ) : AntitoneOn (kernel h) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hs : x^2 ≤ y^2 := by gcongr
  unfold kernel
  have he : Real.exp (-h^2*(1+y^2)/2) ≤ Real.exp (-h^2*(1+x^2)/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg h)]
  calc
    _ ≤ Real.exp (-h^2*(1+x^2)/2)/(1+y^2) := div_le_div_of_nonneg_right he (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)

theorem value_zero (h : ℝ) : value h 0 = 0 := by simp [value]

theorem value_even_h (h a : ℝ) : value (-h) a = value h a := by simp [value,kernel_even_h]

theorem value_nonneg (h a : ℝ) (ha : 0 ≤ a) : 0 ≤ value h a := by
  unfold value
  exact div_nonneg (intervalIntegral.integral_nonneg ha (fun _ _ => kernel_nonneg _ _)) (by positivity [Real.pi_pos])

theorem value_upper (h a : ℝ) (ha : 0 ≤ a) : value h a ≤ a/(2*Real.pi) := by
  unfold value
  apply div_le_div_of_nonneg_right _ (by positivity [Real.pi_pos])
  have he := intervalIntegral.integral_mono_on ha ((kernel_continuous h).intervalIntegrable (μ := volume) 0 a)
    (continuous_const.intervalIntegrable (μ := volume) 0 a) (fun x _ => kernel_le_one h x)
  simpa using he

theorem value_a_deriv (h a : ℝ) : HasDerivAt (value h) (kernel h a/(2*Real.pi)) a := by
  unfold value
  exact (intervalIntegral.integral_hasDerivAt_right ((kernel_continuous h).intervalIntegrable (μ := volume) 0 a)
    ((kernel_continuous h).stronglyMeasurableAtFilter _ _) (kernel_continuous h).continuousAt).div_const _

theorem value_aa_deriv (h a : ℝ) : HasDerivAt (deriv (value h)) (daKernel h a/(2*Real.pi)) a := by
  have he : deriv (value h) = fun t => kernel h t/(2*Real.pi) := funext fun t => (value_a_deriv h t).deriv
  rw [he]
  exact (kernel_a_deriv h a).div_const _

theorem value_h_deriv (h a : ℝ) : HasDerivAt (fun x => value x a)
    ((∫ t in 0..a, dhKernel h t)/(2*Real.pi)) h := by
  have hC (s : ℝ) : Continuous (dhKernel s) := by unfold dhKernel; fun_prop
  have hs : Ioo (h-1) (h+1) ∈ 𝓝 h := Ioo_mem_nhds (by linarith) (by linarith)
  have hb : ∀ᵐ t ∂volume, t ∈ uIoc 0 a → ∀ s ∈ Ioo (h-1) (h+1), ‖dhKernel s t‖ ≤ |h|+1 := by
    apply Eventually.of_forall
    intro t _ s hst
    have hst' : h-1 < s ∧ s < h+1 := hst
    have hsa : |s| ≤ |h|+1 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self h,neg_abs_le h]
    have he : Real.exp (-s^2*(1+t^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg t)])
    rw [dhKernel,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ ≤ _ := by simpa using hsa
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun s => (kernel_continuous s).aestronglyMeasurable)
    ((kernel_continuous h).intervalIntegrable (μ := volume) 0 a) (hC h).aestronglyMeasurable hb
    (continuous_const.intervalIntegrable (μ := volume) 0 a)
    (Eventually.of_forall fun t _ s _ => kernel_h_deriv s t)).2
  exact hd.div_const _

theorem value_hh_deriv (h a : ℝ) : HasDerivAt (deriv (fun x => value x a))
    ((∫ t in 0..a, dhhKernel h t)/(2*Real.pi)) h := by
  have hC (s : ℝ) : Continuous (dhKernel s) := by unfold dhKernel; fun_prop
  have hCC (s : ℝ) : Continuous (dhhKernel s) := by unfold dhhKernel; fun_prop
  have hs : Ioo (h-1) (h+1) ∈ 𝓝 h := Ioo_mem_nhds (by linarith) (by linarith)
  let bound := fun t : ℝ => (|h|+1)^2*(1+t^2)+1
  have hb : ∀ᵐ t ∂volume, t ∈ uIoc 0 a → ∀ s ∈ Ioo (h-1) (h+1), ‖dhhKernel s t‖ ≤ bound t := by
    apply Eventually.of_forall
    intro t _ s hst
    have hst' : h-1 < s ∧ s < h+1 := hst
    have hsa : |s| ≤ |h|+1 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self h,neg_abs_le h]
    have he : Real.exp (-s^2*(1+t^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg t)])
    have hp : 0 ≤ s^2*(1+t^2) := by positivity
    have hsq : s^2 ≤ (|h|+1)^2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg _) hsa 2
    rw [dhhKernel,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |s^2*(1+t^2)-1| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ ≤ s^2*(1+t^2)+1 := by
        rw [mul_one,abs_le]
        exact ⟨by linarith,by linarith⟩
      _ ≤ bound t := by dsimp [bound]; gcongr
  have hcb : Continuous bound := by dsimp [bound]; fun_prop
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun s => (hC s).aestronglyMeasurable)
    ((hC h).intervalIntegrable (μ := volume) 0 a) (hCC h).aestronglyMeasurable hb
    (hcb.intervalIntegrable (μ := volume) 0 a)
    (Eventually.of_forall fun t _ s _ => kernel_hh_deriv s t)).2
  apply (hd.div_const (2*Real.pi)).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => (value_h_deriv s a).deriv

theorem value_ha_deriv (h a : ℝ) : HasDerivAt (fun t => deriv (fun s => value s t) h)
    (dhKernel h a/(2*Real.pi)) a := by
  have he : (fun t => deriv (fun s => value s t) h) = fun t => (∫ u in 0..t, dhKernel h u)/(2*Real.pi) :=
    funext fun t => (value_h_deriv h t).deriv
  rw [he]
  have hc : Continuous (dhKernel h) := by unfold dhKernel; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 a)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).div_const _

theorem value_ah_deriv (h a : ℝ) : HasDerivAt (fun s => deriv (value s) a)
    (dhKernel h a/(2*Real.pi)) h := by
  have he : (fun s => deriv (value s) a) = fun s => kernel s a/(2*Real.pi) :=
    funext fun s => (value_a_deriv s a).deriv
  rw [he]
  exact (kernel_h_deriv h a).div_const _

/-- Smoothness jointly in both arguments follows after changing to a fixed
    integration interval; this includes a=0, h=0, and negative a. -/
theorem value_fixed_interval (h a : ℝ) : value h a = a*(∫ t in 0..1, kernel h (a*t))/(2*Real.pi) := by
  by_cases ha : a = 0
  · simp [ha,value]
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (kernel h) ha
  simp only [mul_zero,mul_one,smul_eq_mul] at he
  unfold value
  rw [he,← mul_assoc,mul_inv_cancel₀ ha,one_mul]

theorem value_joint_smooth (n : ℕ∞) : ContDiff ℝ n (fun p : ℝ × ℝ => value p.1 p.2) := by
  have hc : ContDiff ℝ n (fun q : (ℝ × ℝ) × ℝ => kernel q.1.1 (q.1.2*q.2)) := by
    unfold kernel
    fun_prop (disch := (intro; positivity))
  have hI := hc.parametric_intervalIntegral (a := 0) (b := 1) (μ := volume)
  have h := (contDiff_snd.mul hI).div_const (2*Real.pi)
  convert h using 1
  ext p
  exact value_fixed_interval p.1 p.2

/-- Real rectangle quadrature bounds, with rigorous error equal to the
    difference of the two monotone sums. -/
theorem grid_bounds (h d : ℝ) (N : ℕ) (hd : 0 < d) :
    d*(∑ i ∈ Finset.range N, kernel h (d*(i+1))) ≤ (∫ t in 0..d*N, kernel h t) ∧
    (∫ t in 0..d*N, kernel h t) ≤ d*(∑ i ∈ Finset.range N, kernel h (d*i)) := by
  have hi := intervalIntegral.integral_comp_mul_left (a := 0) (b := (N:ℝ)) (kernel h) hd.ne'
  simp only [mul_zero,smul_eq_mul] at hi
  have hs : AntitoneOn (fun t : ℝ => kernel h (d*t)) (Icc 0 (0+(N:ℝ))) := by
    intro x hx y hy hxy
    exact kernel_antitone h (mul_nonneg hd.le hx.1) (mul_nonneg hd.le hy.1) (mul_le_mul_of_nonneg_left hxy hd.le)
  have hl := hs.sum_le_integral
  have hu := hs.integral_le_sum
  simp only [zero_add,Nat.cast_add,Nat.cast_one] at hl hu
  rw [hi] at hl hu
  constructor
  · have hh := mul_le_mul_of_nonneg_left hl hd.le
    rwa [← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul] at hh
  · have hh := mul_le_mul_of_nonneg_left hu hd.le
    rwa [← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul] at hh

end AxiomADResearch.OwenTReference
