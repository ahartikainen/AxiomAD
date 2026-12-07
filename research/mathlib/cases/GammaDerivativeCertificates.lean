import ElementaryRangeCertificates
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

namespace AxiomADResearch.GammaDerivativeCertificates
open Real Set Filter
open scoped BigOperators Topology
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates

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

def reciprocalSum (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1/(x+i)

/-- Certified positive-real digamma. The shift can be refined independently
    of the log series order. This elementary reference is O(n), not a libm kernel. -/
def psiFull (x : ℚ) (n order : ℕ) : Option Bounds :=
  if 0 < x ∧ 1 ≤ n then do
    let lo ← logAuto (x+n-1) order
    let hi ← logAuto (x+n) order
    pure ⟨lo.lo-reciprocalSum x n,hi.hi-reciprocalSum x n⟩
  else none

theorem psi_full_sound (x : ℚ) (n order : ℕ) (b : Bounds) (h : psiFull x n order = some b) :
    0 < x ∧ b.encloses (psi (x : ℝ)) := by
  unfold psiFull at h
  split at h
  next hx =>
    cases hl : logAuto (x+n-1) order <;> simp [hl] at h
    next l =>
      cases hu : logAuto (x+n) order <;> simp [hu] at h
      next u =>
        subst b
        have hs := psi_shift_bounds (x : ℝ) (by exact_mod_cast hx.1) n hx.2
        have he := (log_auto_sound _ _ _ hl).2
        have he' := (log_auto_sound _ _ _ hu).2
        unfold Bounds.encloses at he he' ⊢
        simp only [reciprocalSum]
        push_cast at he he' ⊢
        exact ⟨hx.1, ⟨by linarith only [hs.1,he.1],by linarith only [hs.2,he'.2]⟩⟩
  next _ => contradiction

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

def squareSum (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1/(x+i)^2

def trigammaFull (x : ℚ) (n : ℕ) : Option Bounds :=
  if 0 < x ∧ 1 ≤ n then
    some ⟨squareSum x n+1/(x+n),squareSum x n+1/(x+n-1)⟩
  else none

theorem trigamma_full_sound (x : ℚ) (n : ℕ) (b : Bounds) (h : trigammaFull x n = some b) :
    0 < x ∧ b.encloses (trigamma (x : ℝ)) := by
  unfold trigammaFull at h
  split at h
  next hx =>
    simp only [Option.some.injEq] at h
    subst b
    have hxp : 0 < (x : ℝ) := by exact_mod_cast hx.1
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hx.2
    have ht := trigamma_tail ((x : ℝ)+n) (by linarith)
    refine ⟨hx.1,?_⟩
    unfold Bounds.encloses
    simp only [squareSum]
    push_cast
    rw [trigamma_shift _ hxp n]
    exact ⟨add_le_add_right ht.1 _,add_le_add_right ht.2 _⟩
  next _ => contradiction

end AxiomADResearch.GammaDerivativeCertificates
