module
public import HypergeometricSeriesCertificates
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace AxiomADResearch.HypergeometricArgumentJets
open HypergeometricSeriesCertificates SeriesTailCertificates Filter Set
open scoped Topology BigOperators
set_option maxHeartbeats 600000

theorem ratio_tendsto (a b z : ℝ) : Tendsto (ratio a b z) atTop (𝓝 |z|) := by
  have h (s : ℝ) : Tendsto (fun n : ℕ => |s|/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add (h a)
  have h2 := (tendsto_const_nhds (x := (1:ℝ))).add (h b)
  unfold ratio
  simpa using (h1.mul h2).mul_const |z|

theorem ratio_eventual (a b z : ℝ) (hz : |z| < 1) : ∃ N : ℕ, 0 < N ∧ ratio a b z N < 1 := by
  have he := (ratio_tendsto a b z).eventually (gt_mem_nhds hz)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  exact ⟨N+1,by omega,hN _ (by omega)⟩

theorem terms_summable (a b c z : ℝ) (hc : 0 < c) (hz : |z| < 1) : Summable (term a b c z) := by
  obtain ⟨N,hN,hr⟩ := ratio_eventual a b z hz
  exact ratio_summable _ _ _ (ratio_nonneg _ _ _ _) hr (ratio_bound _ _ _ _ hc _ hN)

theorem term_power (a b c z : ℝ) (n : ℕ) : term a b c z n = term a b c 1 n * z^n := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    simp only [term.eq_2,ih,pow_succ]
    ring

theorem shift_coefficient (a b c : ℝ) (hc : 0 < c) (n : ℕ) :
    ((n:ℝ)+1)*term a b c 1 (n+1) = (a*b/c)*term (a+1) (b+1) (c+1) 1 n := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term.eq_2 a b c 1 (n+1),term.eq_2 (a+1) (b+1) (c+1) 1 n]
    have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hq : (0:ℝ) < (n:ℝ)+2 := by positivity
    have hr : 0 < c+(n:ℝ)+1 := by positivity
    have he : term a b c 1 (n+1) = (a*b/c)*term (a+1) (b+1) (c+1) 1 n / ((n:ℝ)+1) := by
      apply (eq_div_iff hp.ne').2
      simpa [mul_comm] using ih
    rw [he]
    push_cast
    field_simp [hp.ne',hq.ne',hr.ne',show (1+c+(n:ℝ)) ≠ 0 by positivity]
    ring

theorem term_derivative (a b c z : ℝ) (hc : 0 < c) (n : ℕ) :
    HasDerivAt (fun x => term a b c x (n+1)) ((a*b/c)*term (a+1) (b+1) (c+1) z n) z := by
  have hd := ((hasDerivAt_id z).pow (n+1)).const_mul (term a b c 1 (n+1))
  convert hd using 1
  · ext x
    exact term_power a b c x (n+1)
  · rw [term_power (a+1) (b+1) (c+1) z n]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,id_eq,mul_one]
    calc
      _ = (((a*b/c)*term (a+1) (b+1) (c+1) 1 n)*z^n) := by ring
      _ = _ := by rw [← shift_coefficient a b c hc n]; ring

theorem term_abs_mono (a b c x r : ℝ) (hr : |x| ≤ r) (n : ℕ) :
    |term a b c x n| ≤ |term a b c r n| := by
  rw [term_power a b c x n,term_power a b c r n,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg ((abs_nonneg x).trans hr)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr _) (abs_nonneg _)

/-- Actual analytic derivative of Mathlib's 2F1 on the open real unit disk.
    Parameters are fixed; differentiating them needs separate proofs. -/
theorem argument_derivative (a b c z : ℝ) (hc : 0 < c) (hz : |z| < 1) :
    HasDerivAt (ordinaryHypergeometric (𝔸 := ℝ) a b c)
      ((a*b/c)*ordinaryHypergeometric (𝔸 := ℝ) (a+1) (b+1) (c+1) z) z := by
  let r := (|z|+1)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : |z| < r := by dsimp [r]; linarith
  have hcs : 0 < c+1 := by positivity
  have hs := (terms_summable (a+1) (b+1) (c+1) r hcs (by rwa [abs_of_pos hr])).abs.mul_left |a*b/c|
  have hg (n : ℕ) (y : ℝ) (_ : y ∈ Ioo (-r) r) := term_derivative a b c y hc n
  have hm (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-r) r) :
      ‖(a*b/c)*term (a+1) (b+1) (c+1) y n‖ ≤ |a*b/c| * |term (a+1) (b+1) (c+1) r n| := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (term_abs_mono _ _ _ _ _ (abs_le.mpr ⟨hy.1.le,hy.2.le⟩) _) (abs_nonneg _)
  have hz0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  have hz' : z ∈ Ioo (-r) r := abs_lt.mp hzr
  have hsum : Summable (fun n => term a b c 0 (n+1)) :=
    (summable_nat_add_iff 1).2 (terms_summable a b c 0 hc (by norm_num))
  have hd := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo isPreconnected_Ioo hg hm hz0 hsum hz'
  have hfull := hd.const_add 1
  rw [value_eq_series _ _ _ _ hcs,← tsum_mul_left]
  apply hfull.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (a := -1) (b := 1) (abs_lt.mp hz).1 (abs_lt.mp hz).2] with y hy
  rw [value_eq_series _ _ _ _ hc]
  have he := (terms_summable a b c y hc (abs_lt.mpr hy)).sum_add_tsum_nat_add 1
  simpa [term] using he.symm

theorem argument_second_derivative (a b c z : ℝ) (hc : 0 < c) (hz : |z| < 1) :
    HasDerivAt (deriv (ordinaryHypergeometric (𝔸 := ℝ) a b c))
      ((a*b/c)*((a+1)*(b+1)/(c+1))*ordinaryHypergeometric (𝔸 := ℝ) (a+2) (b+2) (c+2) z) z := by
  have hd := (argument_derivative (a+1) (b+1) (c+1) z (by positivity) hz).const_mul (a*b/c)
  have he : ∀ x : ℝ, (x+1)+1 = x+2 := fun x => by ring
  simp only [he,mul_assoc] at hd ⊢
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (a := -1) (b := 1) (abs_lt.mp hz).1 (abs_lt.mp hz).2] with y hy
  exact (argument_derivative a b c y hc (abs_lt.mpr hy)).deriv

/-- Scale a midpoint-radius pair without assuming the multiplier is positive. -/
def scaleBall (k : ℚ) (b : ℚ × ℚ) : ℚ × ℚ := (k*b.1,|k| * b.2)

def certifyJet (a b c z : ℚ) (N : ℕ) : Option ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) := do
  if |z| < 1 then
    let v ← certify a b c z N
    let d ← certify (a+1) (b+1) (c+1) z N
    let h ← certify (a+2) (b+2) (c+2) z N
    pure (v,scaleBall (a*b/c) d,scaleBall ((a*b/c)*((a+1)*(b+1)/(c+1))) h)
  else none

def Encloses (b : ℚ × ℚ) (x : ℝ) : Prop := |x-(b.1:ℝ)| ≤ (b.2:ℝ)

theorem scale_ball_sound (k : ℚ) (b : ℚ × ℚ) (x : ℝ) (hx : Encloses b x) :
    Encloses (scaleBall k b) ((k:ℝ)*x) := by
  unfold Encloses scaleBall at *
  push_cast
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem certify_encloses (a b c z : ℚ) (N : ℕ) (bnd : ℚ × ℚ) (h : certify a b c z N = some bnd) :
    0 < (c:ℝ) ∧ Encloses bnd (ordinaryHypergeometric (𝔸 := ℝ) (a:ℝ) (b:ℝ) (c:ℝ) (z:ℝ)) := by
  obtain ⟨p,e⟩ := bnd
  obtain ⟨hc,_,he⟩ := certify_sound a b c z N p e h
  exact ⟨hc,he⟩

theorem certify_jet_sound (a b c z : ℚ) (N : ℕ) (v d h : ℚ × ℚ)
    (hh : certifyJet a b c z N = some (v,d,h)) :
    let f := ordinaryHypergeometric (𝔸 := ℝ) (a:ℝ) (b:ℝ) (c:ℝ)
    Encloses v (f z) ∧ Encloses d (deriv f z) ∧ Encloses h (deriv (deriv f) z) := by
  dsimp only
  unfold certifyJet at hh
  split at hh
  next hz =>
    obtain ⟨v0,hv,hh⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨d0,hd,hh⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨h0,hq,hh⟩ := Option.bind_eq_some_iff.mp hh
    simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl,rfl⟩ := hh
    obtain ⟨hc,hv⟩ := certify_encloses _ _ _ _ _ _ hv
    obtain ⟨_,hd⟩ := certify_encloses _ _ _ _ _ _ hd
    obtain ⟨_,hq⟩ := certify_encloses _ _ _ _ _ _ hq
    have hz' : |(z:ℝ)| < 1 := by exact_mod_cast hz
    rw [(argument_derivative _ _ _ _ hc hz').deriv,(argument_second_derivative _ _ _ _ hc hz').deriv]
    refine ⟨hv,?_,?_⟩
    · have he := scale_ball_sound (a*b/c) _ _ hd
      push_cast at he
      exact he
    · have he := scale_ball_sound ((a*b/c)*((a+1)*(b+1)/(c+1))) _ _ hq
      push_cast at he
      exact he
  next _ => contradiction


end AxiomADResearch.HypergeometricArgumentJets
