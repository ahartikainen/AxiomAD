module
public import AdaptiveGrid
public import OwenTNumericalJets

@[expose] public section

namespace AxiomADResearch.OwenTConvergence
open Filter Set RationalQuadrature IntervalConvergence AdaptiveGrid OwenTNumericalJets OwenTReference
open scoped Topology
set_option maxHeartbeats 800000

/-- Use a fixed sound positive enclosure only at insufficient precision.
    Eventually the arbitrary-precision enclosure always passes the guard. -/
def positivePi (n : ℕ) : Interval :=
  if 0 < (AdaptivePi.enclosure n).lo then AdaptivePi.enclosure n else piInterval

theorem positive_pi_sound (n : ℕ) : Encloses (positivePi n) Real.pi := by
  unfold positivePi
  split
  · exact AdaptivePi.enclosure_sound n
  · exact pi_sound

theorem positive_pi_low (n : ℕ) : 0 < (positivePi n).lo := by
  unfold positivePi
  split
  · assumption
  · norm_num [piInterval]

theorem positive_pi_tight : Tight atTop positivePi Real.pi := by
  have h : ∀ᶠ n in atTop, AdaptivePi.enclosure n = positivePi n := by
    filter_upwards [eventual_positive atTop _ _ pi_tight Real.pi_pos] with n hn
    simp [positivePi,hn]
  exact ⟨pi_tight.low.congr' (h.mono (fun _ he => congrArg (fun b : Interval => (b.lo:ℝ)) he)),
    pi_tight.high.congr' (h.mono (fun _ he => congrArg (fun b : Interval => (b.hi:ℝ)) he))⟩

def normalizationAt (n : ℕ) : Interval := positiveInv (scale 2 (positivePi n))

theorem normalization_at_sound (n : ℕ) : Encloses (normalizationAt n) (1/(2*Real.pi)) := by
  have hp : 0 < (scale 2 (positivePi n)).lo := by
    have hl := positive_pi_low n
    unfold scale product point
    dsimp only
    simp only [min_self,lt_min_iff]
    have he : (positivePi n).lo ≤ (positivePi n).hi := by exact_mod_cast (positive_pi_sound n).1.trans (positive_pi_sound n).2
    exact ⟨by linarith,by linarith⟩
  simpa [normalizationAt] using positive_inv_sound _ _ (scale_sound 2 (positivePi n) _ (positive_pi_sound n)) hp

theorem normalization_at_tight : Tight atTop normalizationAt (1/(2*Real.pi)) := by
  exact positive_inv_tight atTop _ _ (scale_tight atTop 2 _ _ positive_pi_tight) (by positivity [Real.pi_pos])

def normalizeAt (n : ℕ) (b : Interval) : Interval := product b (normalizationAt n)

theorem normalize_at_sound (n : ℕ) (b : Interval) (x : ℝ) (hb : Encloses b x) :
    Encloses (normalizeAt n b) (x/(2*Real.pi)) := by
  simpa [normalizeAt,div_eq_mul_inv] using product_sound _ _ _ _ hb (normalization_at_sound n)

theorem normalize_at_tight (b : ℕ → Interval) (x : ℝ) (hb : Tight atTop b x) :
    Tight atTop (fun n => normalizeAt n (b n)) (x/(2*Real.pi)) := by
  simpa [normalizeAt,div_eq_mul_inv] using product_tight atTop _ _ _ _ hb normalization_at_tight

theorem den_tight (b : ℕ → Interval) (x : ℝ) (hb : Tight atTop b x) :
    Tight atTop (fun n => den (b n)) (1+x^2) := by
  simpa only [den,Rat.cast_one] using plus_tight atTop _ _ _ _ (const_tight atTop 1) (square_tight atTop _ _ hb)

theorem exponential_tight (ns : ℕ → ℕ) (h t : ℕ → Interval) (x y : ℝ)
    (hn : Tendsto ns atTop atTop) (hx : Tight atTop h x) (hy : Tight atTop t y) :
    Tight atTop (fun n => exponential (ns n) (h n) (t n)) (Real.exp (-x^2*(1+y^2)/2)) := by
  have ht := exp_interval_tight atTop _ ns _ (scale_tight atTop (-1/2) _ _
    (product_tight atTop _ _ _ _ (square_tight atTop _ _ hx) (den_tight t y hy))) hn
  unfold exponential
  convert ht using 2
  push_cast
  ring

theorem value_kernel_tight (ns : ℕ → ℕ) (h t : ℕ → Interval) (x y : ℝ)
    (hn : Tendsto ns atTop atTop) (hx : Tight atTop h x) (hy : Tight atTop t y) :
    Tight atTop (fun n => valueKernel (ns n) (h n) (t n)) (kernel x y) := by
  simpa [valueKernel,kernel,div_eq_mul_inv] using product_tight atTop _ _ _ _ (exponential_tight ns h t x y hn hx hy)
    (positive_inv_tight atTop _ _ (den_tight t y hy) (by positivity))

theorem h_kernel_tight (ns : ℕ → ℕ) (h t : ℕ → Interval) (x y : ℝ)
    (hn : Tendsto ns atTop atTop) (hx : Tight atTop h x) (hy : Tight atTop t y) :
    Tight atTop (fun n => hKernel (ns n) (h n) (t n)) (dhKernel x y) :=
  product_tight atTop _ _ _ _ (neg_tight atTop _ _ hx) (exponential_tight ns h t x y hn hx hy)

theorem hh_kernel_tight (ns : ℕ → ℕ) (h t : ℕ → Interval) (x y : ℝ)
    (hn : Tendsto ns atTop atTop) (hx : Tight atTop h x) (hy : Tight atTop t y) :
    Tight atTop (fun n => hhKernel (ns n) (h n) (t n)) (dhhKernel x y) := by
  have he := product_tight atTop _ _ _ _ (plus_tight atTop _ _ _ _ (product_tight atTop _ _ _ _
    (square_tight atTop _ _ hx) (den_tight t y hy)) (const_tight atTop (-1))) (exponential_tight ns h t x y hn hx hy)
  simpa [hhKernel,dhhKernel,sub_eq_add_neg] using he

theorem a_kernel_tight (ns : ℕ → ℕ) (h t : ℕ → Interval) (x y : ℝ)
    (hn : Tendsto ns atTop atTop) (hx : Tight atTop h x) (hy : Tight atTop t y) :
    Tight atTop (fun n => aKernel (ns n) (h n) (t n)) (daKernel x y) := by
  have ht := product_tight atTop _ _ _ _ (product_tight atTop _ _ _ _ (neg_tight atTop _ _ hy)
    (plus_tight atTop _ _ _ _ (square_tight atTop _ _ hx) (scale_tight atTop 2 _ _
      (positive_inv_tight atTop _ _ (den_tight t y hy) (by positivity))))) (value_kernel_tight ns h t x y hn hx hy)
  simpa [aKernel,daKernel,div_eq_mul_inv] using ht

/-- Same full-cell integrator as round 29, now with actual convergence at
    exact rational upper limits. No monotonicity of the kernel is needed. -/
theorem integrate_tight (a : ℚ) (f : ℕ → Interval → Interval) (g : ℝ → ℝ)
    (hc : Consistent f g) (hs : ∀ n b t, Encloses b t → Encloses (f n b) (g t))
    (hg : Continuous g) : Tight atTop (fun n => integrate n (point a) (f n)) (∫ t in 0..(a:ℝ), g t) := by
  have he : Consistent (fun n b => f n (product (point a) b)) (fun t => g ((a:ℝ)*t)) := by
    intro ns b x hn hb
    exact hc ns _ _ hn (product_tight atTop _ _ _ _ (const_tight atTop a) hb)
  have ht := grid_tight _ _ he (fun n b t ht => hs n _ _ (product_sound _ _ _ _ (point_sound a) ht)) (hg.comp (continuous_const.mul continuous_id))
  have hp := product_tight atTop _ _ _ _ (const_tight atTop a) ht
  have eq : (∫ t in 0..(a:ℝ), g t) = (a:ℝ)*(∫ t in (0:ℝ)..1, g ((a:ℝ)*t)) := by
    by_cases ha : (a:ℝ) = 0
    · simp [ha]
    have heq := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) g ha
    simp only [mul_zero,mul_one,smul_eq_mul] at heq
    rw [heq,← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  rw [eq]
  exact hp

def certifyAdaptive (n : ℕ) (h a : Interval) : Jet :=
  ⟨normalizeAt n (integrate n a (valueKernel n h)),
   normalizeAt n (integrate n a (hKernel n h)),
   normalizeAt n (valueKernel n h a),
   normalizeAt n (integrate n a (hhKernel n h)),
   normalizeAt n (hKernel n h a),
   normalizeAt n (aKernel n h a)⟩

theorem adaptive_sound (n : ℕ) (h a : Interval) (x y : ℝ) (hx : Encloses h x) (hy : Encloses a y) :
    let j := certifyAdaptive n h a
    Encloses j.value (value x y) ∧
    Encloses j.h (deriv (fun t => value t y) x) ∧
    Encloses j.a (deriv (value x) y) ∧
    Encloses j.hh (deriv (deriv (fun t => value t y)) x) ∧
    Encloses j.ha (deriv (fun t => deriv (fun s => value s t) x) y) ∧
    Encloses j.ha (deriv (fun t => deriv (value t) y) x) ∧
    Encloses j.aa (deriv (deriv (value x)) y) := by
  dsimp only [certifyAdaptive]
  rw [(value_h_deriv x y).deriv,(value_a_deriv x y).deriv,(value_hh_deriv x y).deriv,
    (value_ha_deriv x y).deriv,(value_ah_deriv x y).deriv,(value_aa_deriv x y).deriv]
  have hd : Continuous (dhKernel x) := by unfold dhKernel; fun_prop
  have hdd : Continuous (dhhKernel x) := by unfold dhhKernel; fun_prop
  exact ⟨normalize_at_sound _ _ _ (integrate_sound n a y hy _ _ (kernel_continuous x)
        (fun b t ht => value_kernel_sound n h b x t hx ht)),
    normalize_at_sound _ _ _ (integrate_sound n a y hy _ _ hd
        (fun b t ht => h_kernel_sound n h b x t hx ht)),
    normalize_at_sound _ _ _ (value_kernel_sound n h a x y hx hy),
    normalize_at_sound _ _ _ (integrate_sound n a y hy _ _ hdd
        (fun b t ht => hh_kernel_sound n h b x t hx ht)),
    normalize_at_sound _ _ _ (h_kernel_sound n h a x y hx hy),
    normalize_at_sound _ _ _ (h_kernel_sound n h a x y hx hy),
    normalize_at_sound _ _ _ (a_kernel_sound n h a x y hx hy)⟩

theorem adaptive_tight (h a : ℚ) :
    let f := fun n => certifyAdaptive n (point h) (point a)
    Tight atTop (fun n => (f n).value) (value h a) ∧
    Tight atTop (fun n => (f n).h) (deriv (fun t => value t a) h) ∧
    Tight atTop (fun n => (f n).a) (deriv (value h) a) ∧
    Tight atTop (fun n => (f n).hh) (deriv (deriv (fun t => value t a)) h) ∧
    Tight atTop (fun n => (f n).ha) (deriv (fun t => deriv (fun s => value s t) h) a) ∧
    Tight atTop (fun n => (f n).aa) (deriv (deriv (value h)) a) := by
  dsimp only [certifyAdaptive]
  rw [(value_h_deriv h a).deriv,(value_a_deriv h a).deriv,(value_hh_deriv h a).deriv,
    (value_ha_deriv h a).deriv,(value_aa_deriv h a).deriv]
  have hd : Continuous (dhKernel h) := by unfold dhKernel; fun_prop
  have hdd : Continuous (dhhKernel h) := by unfold dhhKernel; fun_prop
  have ht := const_tight (atTop : Filter ℕ) h
  have ha := const_tight (atTop : Filter ℕ) a
  exact ⟨normalize_at_tight _ _ (integrate_tight a _ _ (fun ns b x hn hb => value_kernel_tight ns _ b h x hn ht hb)
    (fun n b t hb => value_kernel_sound n _ b h t (point_sound h) hb) (kernel_continuous h)),
    normalize_at_tight _ _ (integrate_tight a _ _ (fun ns b x hn hb => h_kernel_tight ns _ b h x hn ht hb)
    (fun n b t hb => h_kernel_sound n _ b h t (point_sound h) hb) hd),
    normalize_at_tight _ _ (value_kernel_tight id _ _ h a tendsto_id ht ha),
    normalize_at_tight _ _ (integrate_tight a _ _ (fun ns b x hn hb => hh_kernel_tight ns _ b h x hn ht hb)
    (fun n b t hb => hh_kernel_sound n _ b h t (point_sound h) hb) hdd),
    normalize_at_tight _ _ (h_kernel_tight id _ _ h a tendsto_id ht ha),
    normalize_at_tight _ _ (a_kernel_tight id _ _ h a tendsto_id ht ha)⟩

def admitAdaptive (n : ℕ) (h a tol : ℚ) : Option Jet :=
  let j := certifyAdaptive n (point h) (point a)
  if narrow tol j.value && narrow tol j.h && narrow tol j.a && narrow tol j.hh && narrow tol j.ha && narrow tol j.aa then some j else none

theorem narrow_eventual (f : ℕ → Interval) (x : ℝ) (ht : Tight atTop f x) (hs : ∀ n, Encloses (f n) x)
    (tol : ℚ) (hp : 0 < tol) : ∀ᶠ n in atTop, narrow tol (f n) = true := by
  have hp' : (0:ℝ) < tol := by exact_mod_cast hp
  filter_upwards [(tight_width atTop f x ht).eventually (Iio_mem_nhds hp')] with n hn
  have he : width (f n) ≤ tol := by exact_mod_cast (show (width (f n):ℝ) < tol from hn).le
  exact decide_eq_true ⟨width_nonneg _ _ (hs n),he⟩

theorem adaptive_admit_eventual (h a tol : ℚ) (ht : 0 < tol) :
    ∀ᶠ n in atTop, ∃ j, admitAdaptive n h a tol = some j := by
  let f := fun n => certifyAdaptive n (point h) (point a)
  have hs n := adaptive_sound n (point h) (point a) h a (point_sound h) (point_sound a)
  obtain ⟨hv,hh,ha,h2h,hha,h2a⟩ := adaptive_tight h a
  have ev := narrow_eventual _ _ hv (fun n => (hs n).1) tol ht
  have eh := narrow_eventual _ _ hh (fun n => (hs n).2.1) tol ht
  have ea := narrow_eventual _ _ ha (fun n => (hs n).2.2.1) tol ht
  have ehh := narrow_eventual _ _ h2h (fun n => (hs n).2.2.2.1) tol ht
  have eha := narrow_eventual _ _ hha (fun n => (hs n).2.2.2.2.1) tol ht
  have eaa := narrow_eventual _ _ h2a (fun n => (hs n).2.2.2.2.2.2) tol ht
  filter_upwards [ev,eh,ea,ehh,eha,eaa] with n hv hh ha hhh hha haa
  exact ⟨f n,by simp [admitAdaptive,f,hv,hh,ha,hhh,hha,haa]⟩

end AxiomADResearch.OwenTConvergence
