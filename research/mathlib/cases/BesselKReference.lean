module
public import OwenTNumericalJets
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public noncomputable section

namespace AxiomADResearch.BesselKReference
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 600000

/-- The standard positive-argument integral of modified Bessel K of real order
    nu. Higher moments give argument derivatives with alternating signs. -/
def kernel (nu x : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-x*Real.cosh t)*Real.cosh (nu*t)*Real.cosh t^m

def moment (nu x : ℝ) (m : ℕ) : ℝ := ∫ t in Ioi (0:ℝ), kernel nu x m t

def value (nu x : ℝ) : ℝ := moment nu x 0

theorem cosh_pos (t : ℝ) : 0 < Real.cosh t := lt_of_lt_of_le zero_lt_one (Real.one_le_cosh t)

theorem cosh_upper (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  rw [Real.cosh_eq]
  have hp := Real.exp_le_exp.mpr (le_abs_self t)
  have hn := Real.exp_le_exp.mpr (neg_le_abs t)
  linarith

theorem cosh_quadratic_lower (t : ℝ) (ht : 0 ≤ t) : t^2/4 ≤ Real.cosh t := by
  have he := Real.pow_div_factorial_le_exp t ht 2
  norm_num at he
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

theorem kernel_nonneg (nu x t : ℝ) (m : ℕ) : 0 ≤ kernel nu x m t := by
  unfold kernel
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (cosh_pos _).le) (pow_nonneg (cosh_pos _).le _)

theorem kernel_continuous (nu x : ℝ) (m : ℕ) : Continuous (kernel nu x m) := by
  unfold kernel
  fun_prop

theorem kernel_even_order (nu x : ℝ) (m : ℕ) (t : ℝ) : kernel (-nu) x m t = kernel nu x m t := by
  simp [kernel,neg_mul,Real.cosh_neg]

theorem kernel_antitone_x (nu x y t : ℝ) (m : ℕ) (hxy : x ≤ y) :
    kernel nu y m t ≤ kernel nu x m t := by
  unfold kernel
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hxy) (cosh_pos t).le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (cosh_pos _).le) (pow_nonneg (cosh_pos t).le _)

/-- All moments admit the same exponential majorant on a sufficiently large
    tail. The caller chooses a positive decay rate L. -/
theorem kernel_tail_bound (nu x T L t : ℝ) (m : ℕ) (hx : 0 < x)
    (hT : 0 ≤ T) (ht : T ≤ t) (hcut : |nu|+m+L ≤ x*T/4) :
    kernel nu x m t ≤ Real.exp (-L*t) := by
  have ht0 := hT.trans ht
  have hc := cosh_quadratic_lower t ht0
  have hp := cosh_upper (nu*t)
  rw [abs_mul,abs_of_nonneg ht0] at hp
  have hq := cosh_upper t
  rw [abs_of_nonneg ht0] at hq
  have hm := pow_le_pow_left₀ (cosh_pos t).le hq m
  rw [← Real.exp_nat_mul] at hm
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr hx.le))
  have hsum : -x*(t^2/4)+|nu| * t+(m:ℝ)*t ≤ -L*t := by
    have hl := mul_le_mul_of_nonneg_right (hcut.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hx.le) (by norm_num))) ht0
    linarith only [show x*t/4*t = x*(t^2/4) by ring,hl]
  calc
    _ ≤ Real.exp (-x*(t^2/4))*Real.exp (|nu| * t)*Real.exp ((m:ℝ)*t) := by
      unfold kernel
      exact mul_le_mul (mul_le_mul he hp (cosh_pos _).le (Real.exp_pos _).le) hm (pow_nonneg (cosh_pos _).le _) (by positivity)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr hsum

theorem tail_integrable (nu x T L : ℝ) (m : ℕ) (hx : 0 < x) (hT : 0 ≤ T) (hL : 0 < L)
    (hcut : |nu|+m+L ≤ x*T/4) : IntegrableOn (kernel nu x m) (Ioi T) := by
  apply (integrableOn_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) T).mono'
  · exact (kernel_continuous nu x m).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _ _ _)]
    exact kernel_tail_bound nu x T L t m hx hT ht.le hcut

theorem moment_integrable (nu x : ℝ) (m : ℕ) (hx : 0 < x) :
    IntegrableOn (kernel nu x m) (Ioi 0) := by
  let T := 4*(|nu|+m+1)/x
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hcut : |nu|+m+1 ≤ x*T/4 := by dsimp [T]; field_simp [hx.ne']; linarith
  have hi := tail_integrable nu x T 1 m hx hT zero_lt_one hcut
  have hfinite := ((kernel_continuous nu x m).intervalIntegrable (μ := volume) 0 T).1
  rw [← Ioc_union_Ioi_eq_Ioi hT]
  exact hfinite.union hi

theorem tail_integral_bound (nu x T L : ℝ) (m : ℕ) (hx : 0 < x) (hT : 0 ≤ T) (hL : 0 < L)
    (hcut : |nu|+m+L ≤ x*T/4) :
    0 ≤ (∫ t in Ioi T, kernel nu x m t) ∧
    (∫ t in Ioi T, kernel nu x m t) ≤ Real.exp (-L*T)/L := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun _ _ => kernel_nonneg _ _ _ _),?_⟩
  have he := setIntegral_mono_on (tail_integrable nu x T L m hx hT hL hcut)
    (integrableOn_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) T) measurableSet_Ioi
    (fun t ht => kernel_tail_bound nu x T L t m hx hT ht.le hcut)
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hL),neg_div_neg_eq] at he
  exact he

theorem moment_truncation (nu x T L : ℝ) (m : ℕ) (hx : 0 < x) (hT : 0 ≤ T) (hL : 0 < L)
    (hcut : |nu|+m+L ≤ x*T/4) :
    (∫ t in 0..T, kernel nu x m t) ≤ moment nu x m ∧
    moment nu x m ≤ (∫ t in 0..T, kernel nu x m t)+Real.exp (-L*T)/L := by
  have he := intervalIntegral.integral_interval_add_Ioi (moment_integrable nu x m hx)
    (tail_integrable nu x T L m hx hT hL hcut)
  have ht := tail_integral_bound nu x T L m hx hT hL hcut
  unfold moment
  rw [← he]
  constructor <;> linarith [ht.1,ht.2]

theorem kernel_derivative (nu x t : ℝ) (m : ℕ) :
    HasDerivAt (fun y => kernel nu y m t) (-kernel nu x (m+1) t) x := by
  have h := ((((hasDerivAt_id x).neg.mul_const (Real.cosh t)).exp).mul_const (Real.cosh (nu*t))).mul_const (Real.cosh t^m)
  convert h using 1
  · rfl
  · unfold kernel
    simp only [Pi.neg_apply,id_eq,pow_succ]
    ring

theorem moment_derivative (nu x : ℝ) (m : ℕ) (hx : 0 < x) :
    HasDerivAt (fun y => moment nu y m) (-moment nu x (m+1)) x := by
  have hs : Icc (x/2) (2*x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hm (s : ℝ) (j : ℕ) : AEStronglyMeasurable (kernel nu s j) (volume.restrict (Ioi (0:ℝ))) :=
    (kernel_continuous nu s j).aestronglyMeasurable
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ s ∈ Icc (x/2) (2*x),
      ‖-kernel nu s (m+1) t‖ ≤ kernel nu (x/2) (m+1) t := by
    apply Eventually.of_forall
    intro t s hst
    rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _ _ _)]
    exact kernel_antitone_x nu (x/2) s t (m+1) hst.1
  have hd : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ s ∈ Icc (x/2) (2*x),
      HasDerivAt (fun y => kernel nu y m t) (-kernel nu s (m+1) t) s :=
    Eventually.of_forall fun t s _ => kernel_derivative nu s t m
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall fun s => hm s m)
    (moment_integrable nu x m hx) (hm x (m+1)).neg hb
    (moment_integrable nu (x/2) (m+1) (by positivity)) hd).2
  rw [integral_neg] at he
  exact he

theorem value_derivative (nu x : ℝ) (hx : 0 < x) : HasDerivAt (value nu) (-moment nu x 1) x :=
  moment_derivative nu x 0 hx

theorem value_second_derivative (nu x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (value nu)) (moment nu x 2) x := by
  have h := (moment_derivative nu x 1 hx).neg
  rw [neg_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (value_derivative nu y hy).deriv

theorem value_even_order (nu x : ℝ) : value (-nu) x = value nu x := by
  unfold value moment
  apply integral_congr_ae
  exact Eventually.of_forall fun t => kernel_even_order nu x 0 t

theorem moment_nonneg (nu x : ℝ) (m : ℕ) : 0 ≤ moment nu x m :=
  setIntegral_nonneg measurableSet_Ioi (fun _ _ => kernel_nonneg _ _ _ _)

theorem value_nonneg (nu x : ℝ) : 0 ≤ value nu x := moment_nonneg nu x 0

theorem value_score_nonpos (nu x : ℝ) (hx : 0 < x) : deriv (value nu) x ≤ 0 := by
  rw [(value_derivative nu x hx).deriv]
  exact neg_nonpos.mpr (moment_nonneg nu x 1)

theorem value_curvature_nonneg (nu x : ℝ) (hx : 0 < x) : 0 ≤ deriv (deriv (value nu)) x := by
  rw [(value_second_derivative nu x hx).deriv]
  exact moment_nonneg nu x 2

end AxiomADResearch.BesselKReference
