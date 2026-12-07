module
public import ScalarJetReference
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

namespace AxiomADResearch.GammaCalculusReference
open ScalarJetReference Real Set Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1500000

/-! Port the already proved round 19/21/25 gamma identities and derivatives
    to module mode, using the same actual real Gamma and iterated derivatives.
    These statements are reverified, not new independent results. This avoids
    forcing the interval certificates to import the entire legacy proof stack. -/
noncomputable def lgamma (x : ℝ) : ℝ := Real.log (Real.Gamma x)
noncomputable def psi (x : ℝ) : ℝ := deriv lgamma x

theorem lgamma_step (x : ℝ) (hx : 0 < x) : lgamma (x+1) = lgamma x + Real.log x := by
  unfold lgamma
  rw [Real.Gamma_add_one hx.ne',Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne',add_comm]

theorem lgamma_differentiable (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ lgamma x :=
  (Real.hasDerivAt_Gamma_of_pos hx).differentiableAt.log (Real.Gamma_pos_of_pos hx).ne'

theorem psi_step (x : ℝ) (hx : 0 < x) : psi (x+1) = psi x + 1/x := by
  have h1 := (lgamma_differentiable (x+1) (by linarith)).hasDerivAt.comp x ((hasDerivAt_id x).add_const 1)
  have h2 := (lgamma_differentiable x hx).hasDerivAt.add (Real.hasDerivAt_log hx.ne')
  have he : (fun y : ℝ => lgamma (y+1)) =ᶠ[𝓝 x] (fun y => lgamma y + Real.log y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact lgamma_step y hy
  have h3 := h1.congr_of_eventuallyEq he.symm
  simpa [psi,one_div] using h3.unique h2

theorem psi_shift (x : ℝ) (hx : 0 < x) (n : ℕ) :
    psi (x+n) = psi x + ∑ i ∈ Finset.range n, 1/(x+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,psi_step _ (by positivity),ih,Finset.sum_range_succ]
    ring

theorem psi_upper (x : ℝ) (hx : 0 < x) : psi x ≤ Real.log x := by
  have h := Real.convexOn_log_Gamma.deriv_le_slope (x := x) (y := x+1) hx (by linarith : 0 < x+1)
    (by linarith) (lgamma_differentiable x hx)
  change psi x ≤ slope lgamma x (x+1) at h
  rw [slope_def_field,lgamma_step x hx] at h
  simpa using h

theorem psi_lower (x : ℝ) (hx : 1 < x) : Real.log (x-1) ≤ psi x := by
  have h := Real.convexOn_log_Gamma.slope_le_deriv (x := x-1) (y := x) (by linarith : 0 < x-1)
    (by linarith : 0 < x) (by linarith) (lgamma_differentiable x (by linarith))
  change slope lgamma (x-1) x ≤ psi x at h
  have he := lgamma_step (x-1) (by linarith : 0 < x-1)
  rw [sub_add_cancel] at he
  rw [slope_def_field,he] at h
  simpa using h

theorem psi_shift_bounds (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 1 ≤ n) :
    Real.log (x+n-1) - (∑ i ∈ Finset.range n, 1/(x+i)) ≤ psi x ∧
    psi x ≤ Real.log (x+n) - (∑ i ∈ Finset.range n, 1/(x+i)) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl := psi_lower (x+n) (by linarith)
  have hu := psi_upper (x+n) (by positivity)
  rw [psi_shift x hx n] at hl hu
  exact ⟨by linarith,by linarith⟩

/-- Constant log(n) is important: differentiating the finite sum leaves
    only reciprocal squares, without an extra derivative of log(x+n). -/
noncomputable def psiApprox (n : ℕ) (x : ℝ) : ℝ :=
  Real.log n - ∑ i ∈ Finset.range n, 1/(x+i)

theorem psi_approx_limit (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => psiApprox n x) atTop (𝓝 (psi x)) := by
  have h1 := (Real.tendsto_log_comp_add_sub_log x).comp tendsto_natCast_atTop_atTop
  have h2 := (Real.tendsto_log_comp_add_sub_log (x-1)).comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := psi x)).sub h1
  have hu := (tendsto_const_nhds (x := psi x)).sub h2
  simp only [sub_zero] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hb := (psi_shift_bounds x hx n hn).2
    simp only [Function.comp_apply,psiApprox]
    rw [add_comm (n : ℝ) x]
    linarith only [hb]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hb := (psi_shift_bounds x hx n hn).1
    simp only [Function.comp_apply,psiApprox]
    rw [show (n : ℝ)+(x-1) = x+n-1 by ring]
    linarith only [hb]

noncomputable def trigamma (x : ℝ) : ℝ := ∑' i : ℕ, 1/(x+i)^2

theorem square_summable (x : ℝ) (hx : 0 < x) :
    Summable (fun i : ℕ => 1/(x+i)^2) := by
  have h := (Real.summable_one_div_nat_add_rpow x 2).2 (by norm_num)
  apply h.congr
  intro i
  rw [Real.rpow_two,abs_of_pos (by positivity : 0 < (i : ℝ)+x),add_comm]

theorem psi_approx_derivative (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (psiApprox n) (∑ i ∈ Finset.range n, 1/(x+i)^2) x := by
  have hd : ∀ i : ℕ, HasDerivAt (fun y : ℝ => 1/(y+i)) (-(1/(x+i)^2)) x := by
    intro i
    have h := ((hasDerivAt_id x).add_const (i : ℝ)).inv (by positivity : x+(i : ℝ) ≠ 0)
    convert h using 1
    · ext y; simp [one_div,Pi.inv_apply]
    · simp [one_div,neg_div]
  have hs := HasDerivAt.sum (u := Finset.range n) (fun i _ => hd i)
  have h := (hasDerivAt_const x (Real.log n)).sub hs
  simp only [Finset.sum_neg_distrib,zero_sub,neg_neg] at h
  convert h using 1
  ext y
  simp [psiApprox,Pi.sub_apply,Finset.sum_apply]

/-- The reciprocal-square series is the derivative of actual log-Gamma's
    derivative, not a separately postulated score. -/
theorem trigamma_derivative (x : ℝ) (hx : 0 < x) : HasDerivAt psi (trigamma x) x := by
  have ha : 0 < x/2 := by positivity
  have hU : TendstoUniformlyOn
      (fun n : ℕ => fun y : ℝ => ∑ i ∈ Finset.range n, 1/(y+i)^2)
      trigamma atTop (Ioi (x/2)) := by
    apply tendstoUniformlyOn_tsum_nat (square_summable (x/2) ha)
    intro i y hy
    have hy' : x/2 < y := hy
    have hypos : 0 < y := ha.trans hy'
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/(y+(i : ℝ))^2)]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi hU
  · exact Eventually.of_forall (fun n y hy => psi_approx_derivative n y (ha.trans hy))
  · exact fun y hy => psi_approx_limit y (ha.trans hy)
  · show x/2 < x
    linarith

/-- Finite telescoping bounds, then convergence of the square series. -/
theorem trigamma_tail (x : ℝ) (hx : 1 < x) :
    1/x ≤ trigamma x ∧ trigamma x ≤ 1/(x-1) := by
  have hs := (square_summable x (by linarith)).hasSum.tendsto_sum_nat
  have hlim (c : ℝ) : Tendsto (fun n : ℕ => 1/(c+n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => c+(n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have hsum (n : ℕ) (c : ℝ) :
      (∑ i ∈ Finset.range n, (1/(c+i) - 1/(c+i+1))) = 1/c - 1/(c+n) := by
    calc
      _ = ∑ i ∈ Finset.range n, (1/(c+i) - 1/(c+(↑(i+1) : ℝ))) := by
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        ring
      _ = _ := by simpa using Finset.sum_range_sub' (fun i : ℕ => 1/(c+i)) n
  constructor
  · have hl := (tendsto_const_nhds (x := 1/x)).sub (hlim x)
    simp only [sub_zero] at hl
    apply le_of_tendsto_of_tendsto hl hs
    filter_upwards with n
    change 1/x - 1/(x+n) ≤ ∑ i ∈ Finset.range n, 1/(x+i)^2
    rw [← hsum n x]
    apply Finset.sum_le_sum
    intro i _
    have hp : 0 < x+(i : ℝ) := by positivity
    have hp' : 0 < x+(i : ℝ)+1 := by positivity
    field_simp [hp.ne',hp'.ne']
    nlinarith
  · have hu := (tendsto_const_nhds (x := 1/(x-1))).sub (hlim (x-1))
    simp only [sub_zero] at hu
    apply le_of_tendsto_of_tendsto hs hu
    filter_upwards with n
    change (∑ i ∈ Finset.range n, 1/(x+i)^2) ≤ 1/(x-1) - 1/(x-1+n)
    rw [← hsum n (x-1)]
    apply Finset.sum_le_sum
    intro i _
    have hp : 0 < x+(i : ℝ) := by positivity
    have hp' : 0 < x-1+(i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [show x-1+(i : ℝ)+1 = x+i by ring]
    field_simp [hp.ne',hp'.ne']
    nlinarith

theorem trigamma_shift (x : ℝ) (hx : 0 < x) (n : ℕ) :
    trigamma x = (∑ i ∈ Finset.range n, 1/(x+i)^2) + trigamma (x+n) := by
  unfold trigamma
  rw [← (square_summable x hx).sum_add_tsum_nat_add n]
  congr 1
  apply tsum_congr
  intro i
  push_cast
  ring

/-- Unscaled positive-domain reciprocal power sum. -/
noncomputable def powerSeries (p : ℕ) (x : ℝ) : ℝ := ∑' i : ℕ, 1/(x+i)^p

theorem power_series_summable (p : ℕ) (x : ℝ) (hp : 2 ≤ p) (hx : 0 < x) :
    Summable (fun i : ℕ => 1/(x+i)^p) := by
  have h := (Real.summable_one_div_nat_add_rpow x (p:ℝ)).2 (by exact_mod_cast (show 1 < p by omega))
  apply h.congr
  intro i
  rw [Real.rpow_natCast,abs_of_pos (by positivity : 0 < (i:ℝ)+x),add_comm]

theorem power_series_nonneg (p : ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ powerSeries p x :=
  tsum_nonneg fun _ => by positivity

theorem power_series_shift (p : ℕ) (x : ℝ) (hp : 2 ≤ p) (hx : 0 < x) (n : ℕ) :
    powerSeries p x = (∑ i ∈ Finset.range n, 1/(x+i)^p)+powerSeries p (x+n) := by
  unfold powerSeries
  rw [← (power_series_summable p x hp hx).sum_add_tsum_nat_add n]
  congr 1
  apply tsum_congr
  intro i
  push_cast
  ring

theorem power_series_derivative (p : ℕ) (x : ℝ) (hp : 2 ≤ p) (hx : 0 < x) :
    HasDerivAt (powerSeries p) (-(p:ℝ)*powerSeries (p+1) x) x := by
  have ha : 0 < x/2 := by positivity
  have hd (i : ℕ) (y : ℝ) (hy : y ∈ Ioi (x/2)) :
      HasDerivAt (fun z : ℝ => 1/(z+i)^p) (-(p:ℝ)*(1/(y+i)^(p+1))) y := by
    have hy' : 0 < y := ha.trans hy
    have hn : y+(i:ℝ) ≠ 0 := by positivity
    have h := (hasDerivAt_zpow (-(p:ℤ)) (y+(i:ℝ)) (Or.inl hn)).comp y ((hasDerivAt_id y).add_const (i:ℝ))
    have he : (fun z : ℝ => z ^ (-(p:ℤ))) ∘ (fun z => id z+i) = fun z : ℝ => 1/(z+i)^p := by
      funext z; simp [zpow_neg,one_div]
    rw [he] at h
    apply h.congr_deriv
    rw [show -(p:ℤ)-1 = -((p+1:ℕ):ℤ) by push_cast; ring]
    simp only [Int.cast_neg,Int.cast_natCast,zpow_neg,zpow_natCast,one_div,mul_one]
  have hu : Summable (fun i : ℕ => (p:ℝ)*(1/(x/2+i)^(p+1))) :=
    (power_series_summable (p+1) (x/2) (by omega) ha).mul_left _
  have hb (i : ℕ) (y : ℝ) (hy : y ∈ Ioi (x/2)) :
      ‖-(p:ℝ)*(1/(y+i)^(p+1))‖ ≤ (p:ℝ)*(1/(x/2+i)^(p+1)) := by
    have hy' : 0 < y := ha.trans hy
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by positivity : 0 ≤ 1/(y+(i:ℝ))^(p+1))]
    gcongr
    exact le_of_lt hy
  have hh := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi _).isPreconnected hd hb
    (show x ∈ Ioi (x/2) by change x/2 < x; linarith) (power_series_summable p x hp hx) (show x ∈ Ioi (x/2) by change x/2 < x; linarith)
  unfold powerSeries
  simpa only [tsum_mul_left] using hh

/-- A convergent tail majorant using the verified reciprocal-square tail. -/
theorem power_series_tail (p : ℕ) (y : ℝ) (hp : 2 ≤ p) (hy : 1 < y) :
    powerSeries p y ≤ (1/y^(p-2))*(1/(y-1)) := by
  have hpos : 0 < y := by linarith
  calc
    powerSeries p y ≤ ∑' i : ℕ, (1/y^(p-2))*(1/(y+i)^2) := by
      apply (power_series_summable p y hp hpos).tsum_le_tsum _ ((square_summable y hpos).mul_left _)
      intro i
      have he : (y+(i:ℝ))^p = (y+i)^(p-2)*(y+i)^2 := by
        rw [← pow_add, Nat.sub_add_cancel hp]
      rw [he,← one_div_mul_one_div]
      gcongr
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    _ = (1/y^(p-2))*trigamma y := by rw [trigamma,tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left (trigamma_tail y hy).2 (by positivity)

/-- Polygamma of order m>=1. -/
noncomputable def poly (m : ℕ) (x : ℝ) : ℝ := (-1:ℝ)^(m+1)*(m.factorial:ℝ)*powerSeries (m+1) x

theorem poly_one (x : ℝ) : poly 1 x = trigamma x := by simp [poly,powerSeries,trigamma]

theorem poly_derivative (m : ℕ) (x : ℝ) (hm : 1 ≤ m) (hx : 0 < x) :
    HasDerivAt (poly m) (poly (m+1) x) x := by
  have h := (power_series_derivative (m+1) x (by omega) hx).const_mul ((-1:ℝ)^(m+1)*(m.factorial:ℝ))
  apply h.congr_deriv
  unfold poly
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ (-1:ℝ) (m+1)]
  push_cast
  ring

theorem poly_deriv_eq (m : ℕ) (x : ℝ) (hm : 1 ≤ m) (hx : 0 < x) :
    deriv (poly m) x = poly (m+1) x := (poly_derivative m x hm hx).deriv

/-- The nonzero product guard excludes every pole crossed by the shift. -/
theorem gamma_shift_product (x : ℝ) (m : ℕ)
    (h : (∏ i ∈ Finset.range m, (x+i)) ≠ 0) :
    Real.Gamma (x+m) = (∏ i ∈ Finset.range m, (x+i))*Real.Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ] at h ⊢
    have hp := left_ne_zero_of_mul h
    have hx := right_ne_zero_of_mul h
    rw [Nat.cast_succ,← add_assoc,Real.Gamma_add_one hx,ih hp]
    ring

theorem gamma_shift_nonpole (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (h : (∏ i ∈ Finset.range m, (x+i)) ≠ 0) : ∀ j : ℕ, x ≠ -(j:ℝ) := by
  intro j hj
  have hn := Real.Gamma_pos_of_pos hp
  rw [gamma_shift_product x m h,hj,Real.Gamma_neg_nat_eq_zero,mul_zero] at hn
  exact lt_irrefl _ hn

theorem lgamma_shift_identity (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    lgamma x = lgamma (x+m) - ∑ i ∈ Finset.range m, Real.log (x+i) := by
  have hprod := Finset.prod_ne_zero_iff.mpr hn
  have hnp := gamma_shift_nonpole x m hp hprod
  unfold lgamma
  rw [gamma_shift_product x m hprod,Real.log_mul hprod (Real.Gamma_ne_zero hnp),Real.log_prod hn]
  ring

theorem shift_guards_eventually (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    ∀ᶠ y : ℝ in 𝓝 x, 0 < y+m ∧ ∀ i ∈ Finset.range m, y+(i:ℝ) ≠ 0 := by
  have hpos : ∀ᶠ y : ℝ in 𝓝 x, 0 < y+m := continuousAt_const.eventually_lt
    (continuous_id.add continuous_const).continuousAt hp
  have hne : ∀ᶠ y : ℝ in 𝓝 x, ∀ i ∈ Finset.range m, y+(i:ℝ) ≠ 0 := by
    apply (Finset.eventually_all _).2
    intro i hi
    exact (continuous_id.add continuous_const).continuousAt.eventually_ne (hn i hi)
  exact hpos.and hne

theorem lgamma_shift_derivative (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    HasDerivAt lgamma (psi (x+m) - ∑ i ∈ Finset.range m, 1/(x+i)) x := by
  have h1 := (lgamma_differentiable (x+m) hp).hasDerivAt.comp x ((hasDerivAt_id x).add_const (m:ℝ))
  have h2 : HasDerivAt (fun y : ℝ => ∑ i ∈ Finset.range m, Real.log (y+i))
      (∑ i ∈ Finset.range m, 1/(x+i)) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    have hd := (Real.hasDerivAt_log (hn i hi)).comp x ((hasDerivAt_id x).add_const (i:ℝ))
    simpa [Function.comp_def,one_div] using hd
  have hd := h1.sub h2
  have he : (fun y : ℝ => lgamma (y+m) - ∑ i ∈ Finset.range m, Real.log (y+i)) =ᶠ[𝓝 x] lgamma := by
    filter_upwards [shift_guards_eventually x m hp hn] with y hy
    exact (lgamma_shift_identity y m hy.1 hy.2).symm
  exact (by simpa [psi,Function.comp_def] using hd.congr_of_eventuallyEq he.symm)

theorem psi_shift_general (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    psi x = psi (x+m) - ∑ i ∈ Finset.range m, 1/(x+i) :=
  (lgamma_shift_derivative x m hp hn).deriv

theorem trigamma_shift_general (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    HasDerivAt psi (trigamma (x+m) + ∑ i ∈ Finset.range m, 1/(x+i)^2) x := by
  have h1 := (trigamma_derivative (x+m) hp).comp x ((hasDerivAt_id x).add_const (m:ℝ))
  have h2 : HasDerivAt (fun y : ℝ => ∑ i ∈ Finset.range m, 1/(y+i))
      (∑ i ∈ Finset.range m, -(1/(x+i)^2)) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    have hd := ((hasDerivAt_id x).add_const (i:ℝ)).inv (hn i hi)
    convert hd using 1 <;> simp [one_div,neg_div]; rfl
  have hd := h1.sub h2
  have he : (fun y : ℝ => psi (y+m) - ∑ i ∈ Finset.range m, 1/(y+i)) =ᶠ[𝓝 x] psi := by
    filter_upwards [shift_guards_eventually x m hp hn] with y hy
    exact (psi_shift_general y m hy.1 hy.2).symm
  simpa [Function.comp_def,Finset.sum_neg_distrib,sub_neg_eq_add] using hd.congr_of_eventuallyEq he.symm

/-- The order-k derivative of actual digamma, not an independently postulated
    special function. The order zero case is digamma itself. -/
noncomputable def polyActual : ℕ → ℝ → ℝ
  | 0 => psi
  | k+1 => deriv (polyActual k)

theorem poly_actual_one (x : ℝ) (hx : 0 < x) : polyActual 1 x = poly 1 x := by
  rw [poly_one]
  exact (trigamma_derivative x hx).deriv

theorem poly_actual_positive (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 < x) :
    polyActual k x = poly k x := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; exact poly_actual_one x hx
    have he : polyActual k =ᶠ[𝓝 x] poly k := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih (by omega) y hy
    change deriv (polyActual k) x = _
    rw [he.deriv_eq, (poly_derivative k x (by omega) hx).deriv]

/-- The shift correction uses integer reciprocal powers, valid on both
    signs of the real nonpole domain. -/
noncomputable def shiftedPoly (k m : ℕ) (x : ℝ) : ℝ :=
  poly k (x+m) + (-1:ℝ)^(k+1)*(k.factorial:ℝ)*(∑ i ∈ Finset.range m, 1/(x+i)^(k+1))

theorem reciprocal_power_derivative (p : ℕ) (x c : ℝ) (hx : x+c ≠ 0) :
    HasDerivAt (fun y : ℝ => 1/(y+c)^p) (-(p:ℝ)*(1/(x+c)^(p+1))) x := by
  have h := (hasDerivAt_zpow (-(p:ℤ)) (x+c) (Or.inl hx)).comp x ((hasDerivAt_id x).add_const c)
  have he : (fun y : ℝ => y^(-(p:ℤ))) ∘ (fun y => id y+c) = fun y : ℝ => 1/(y+c)^p := by
    funext y; simp [zpow_neg,one_div]
  rw [he] at h
  apply h.congr_deriv
  rw [show -(p:ℤ)-1 = -((p+1:ℕ):ℤ) by push_cast; ring]
  simp only [Int.cast_neg,Int.cast_natCast,zpow_neg,zpow_natCast,one_div,mul_one]

theorem shifted_poly_derivative (k m : ℕ) (x : ℝ) (hk : 1 ≤ k) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    HasDerivAt (shiftedPoly k m) (shiftedPoly (k+1) m x) x := by
  have h1 := (poly_derivative k (x+m) hk hp).comp x ((hasDerivAt_id x).add_const (m:ℝ))
  have h2 : HasDerivAt (fun y : ℝ => ∑ i ∈ Finset.range m, 1/(y+i)^(k+1))
      (∑ i ∈ Finset.range m, -((k+1:ℕ):ℝ)*(1/(x+i)^(k+1+1))) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact reciprocal_power_derivative (k+1) x i (hn i hi)
  have h := h1.add (h2.const_mul ((-1:ℝ)^(k+1)*(k.factorial:ℝ)))
  convert h using 1
  · rfl
  · simp only [shiftedPoly,Nat.factorial_succ,Nat.cast_mul,mul_one,← Finset.mul_sum]
    rw [pow_succ (-1:ℝ) (k+1)]
    ring

theorem poly_actual_shifted (k m : ℕ) (x : ℝ) (hk : 1 ≤ k) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) : polyActual k x = shiftedPoly k m x := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simpa [polyActual,shiftedPoly,poly_one] using (trigamma_shift_general x m hp hn).deriv
    have he : polyActual k =ᶠ[𝓝 x] shiftedPoly k m := by
      filter_upwards [shift_guards_eventually x m hp hn] with y hy
      exact ih y (by omega) hy.1 hy.2
    change deriv (polyActual k) x = _
    rw [he.deriv_eq,(shifted_poly_derivative k m x (by omega) hp hn).deriv]

theorem poly_actual_derivative (k m : ℕ) (x : ℝ) (hk : 1 ≤ k) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    HasDerivAt (polyActual k) (polyActual (k+1) x) x := by
  rw [poly_actual_shifted (k+1) m x (by omega) hp hn]
  apply (shifted_poly_derivative k m x hk hp hn).congr_of_eventuallyEq
  filter_upwards [shift_guards_eventually x m hp hn] with y hy
  exact poly_actual_shifted k m y hk hy.1 hy.2

/-- Actual derivatives of log-absolute-gamma at any guarded nonpole point. -/
theorem lgamma_actual_jet (m : ℕ) (x : ℝ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    IsJet lgamma x ⟨lgamma x,psi x,polyActual 1 x⟩ := by
  have hnear := shift_guards_eventually x m hp hn
  refine ⟨rfl,?_,?_,?_⟩
  · have h := lgamma_shift_derivative x m hp hn
    rwa [← psi_shift_general x m hp hn] at h
  · have h := trigamma_shift_general x m hp hn
    change HasDerivAt psi (polyActual 1 x) x
    rw [polyActual,polyActual,h.deriv]
    exact h
  · exact hnear.mono fun y hy => (lgamma_shift_derivative y m hy.1 hy.2).differentiableAt

theorem psi_actual_jet (m : ℕ) (x : ℝ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    IsJet psi x ⟨psi x,polyActual 1 x,polyActual 2 x⟩ := by
  apply jet_of_field psi (polyActual 1)
  · filter_upwards [shift_guards_eventually x m hp hn] with y hy
    have h := trigamma_shift_general y m hy.1 hy.2
    simpa only [polyActual,h.deriv] using h
  · exact poly_actual_derivative 1 m x (by decide) hp hn

theorem poly_actual_jet (k m : ℕ) (x : ℝ) (hk : 1 ≤ k) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    IsJet (polyActual k) x ⟨polyActual k x,polyActual (k+1) x,polyActual (k+2) x⟩ := by
  apply jet_of_field (polyActual k) (polyActual (k+1))
  · exact (shift_guards_eventually x m hp hn).mono fun y hy => poly_actual_derivative k m y hk hy.1 hy.2
  · exact poly_actual_derivative (k+1) m x (by omega) hp hn

theorem gamma_actual_first (m : ℕ) (x : ℝ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) : HasDerivAt Real.Gamma (Real.Gamma x*psi x) x := by
  have hnp := gamma_shift_nonpole x m hp (Finset.prod_ne_zero_iff.mpr hn)
  have hg := (Real.differentiableAt_Gamma hnp).hasDerivAt
  have hl := (hg.log (Real.Gamma_ne_zero hnp)).deriv
  change psi x = _ at hl
  rw [hl,mul_div_cancel₀ _ (Real.Gamma_ne_zero hnp).symm.symm]
  exact hg

theorem gamma_actual_jet (m : ℕ) (x : ℝ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    IsJet Real.Gamma x ⟨Real.Gamma x,Real.Gamma x*psi x,Real.Gamma x*(psi x^2+polyActual 1 x)⟩ := by
  apply jet_of_field Real.Gamma (fun y => Real.Gamma y*psi y)
  · exact (shift_guards_eventually x m hp hn).mono fun y hy => gamma_actual_first m y hy.1 hy.2
  · convert (gamma_actual_first m x hp hn).mul (psi_actual_jet m x hp hn).first_deriv using 1
    ring

/-- The positive reciprocal power sum decreases with its argument. -/
theorem power_series_antitone (p : ℕ) (hp : 2 ≤ p) : AntitoneOn (powerSeries p) (Ioi 0) := by
  intro x hx y hy hxy
  apply (power_series_summable p y hp hy).tsum_le_tsum _ (power_series_summable p x hp hx)
  intro i
  have hx' : 0 < x := hx
  gcongr

theorem psi_monotone : MonotoneOn psi (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro x hx
    exact (trigamma_derivative x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx ⊢
    exact (trigamma_derivative x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(trigamma_derivative x hx).deriv]
    exact tsum_nonneg fun _ => by positivity


end AxiomADResearch.GammaCalculusReference
