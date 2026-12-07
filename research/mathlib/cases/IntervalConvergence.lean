module
public import AdaptivePi
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

namespace AxiomADResearch.IntervalConvergence
open Filter Set RationalQuadrature
open scoped Topology BigOperators
set_option maxHeartbeats 600000

def width (b : Interval) : ℚ := b.hi-b.lo

/-- Endpoint convergence; validity of enclosures is a separate premise. -/
structure Tight {ι : Type*} (l : Filter ι) (b : ι → Interval) (x : ℝ) : Prop where
  low : Tendsto (fun n => ((b n).lo:ℝ)) l (𝓝 x)
  high : Tendsto (fun n => ((b n).hi:ℝ)) l (𝓝 x)

theorem width_nonneg (b : Interval) (x : ℝ) (h : Encloses b x) : 0 ≤ width b := by
  unfold width
  exact sub_nonneg.mpr (by exact_mod_cast h.1.trans h.2)

theorem tight_width {ι : Type*} (l : Filter ι) (b : ι → Interval) (x : ℝ) (h : Tight l b x) :
    Tendsto (fun n => (width (b n):ℝ)) l (𝓝 0) := by
  simpa only [width,Rat.cast_sub,sub_self] using h.high.sub h.low

theorem tight_of_width {ι : Type*} (l : Filter ι) (b : ι → Interval) (x : ι → ℝ) (y : ℝ)
    (hx : Tendsto x l (𝓝 y)) (hs : ∀ᶠ n in l, Encloses (b n) (x n))
    (hw : Tendsto (fun n => (width (b n):ℝ)) l (𝓝 0)) : Tight l b y := by
  have hlo : ∀ᶠ n in l, x n-(width (b n):ℝ) ≤ ((b n).lo:ℝ) := by
    filter_upwards [hs] with n hn
    unfold width
    push_cast
    linarith [hn.2]
  have hhi : ∀ᶠ n in l, ((b n).hi:ℝ) ≤ x n+(width (b n):ℝ) := by
    filter_upwards [hs] with n hn
    unfold width
    push_cast
    linarith [hn.1]
  refine ⟨?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hx.sub hw) hx hlo
    filter_upwards [hs] with n hn using hn.1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hx (by simpa only [add_zero] using hx.add hw) _ hhi
    filter_upwards [hs] with n hn using hn.2

theorem point_tight {ι : Type*} (l : Filter ι) (q : ι → ℚ) (x : ℝ)
    (h : Tendsto (fun n => (q n:ℝ)) l (𝓝 x)) : Tight l (fun n => point (q n)) x := ⟨h,h⟩

theorem const_tight {ι : Type*} (l : Filter ι) (q : ℚ) : Tight l (fun _ => point q) q :=
  point_tight l _ _ tendsto_const_nhds

theorem plus_tight {ι : Type*} (l : Filter ι) (a b : ι → Interval) (x y : ℝ)
    (ha : Tight l a x) (hb : Tight l b y) : Tight l (fun n => plus (a n) (b n)) (x+y) := by
  exact ⟨by simpa only [plus,Rat.cast_add] using ha.low.add hb.low,
    by simpa only [plus,Rat.cast_add] using ha.high.add hb.high⟩

theorem neg_tight {ι : Type*} (l : Filter ι) (a : ι → Interval) (x : ℝ)
    (ha : Tight l a x) : Tight l (fun n => neg (a n)) (-x) := by
  exact ⟨by simpa only [neg,Rat.cast_neg] using ha.high.neg,
    by simpa only [neg,Rat.cast_neg] using ha.low.neg⟩

theorem product_tight {ι : Type*} (l : Filter ι) (a b : ι → Interval) (x y : ℝ)
    (ha : Tight l a x) (hb : Tight l b y) : Tight l (fun n => product (a n) (b n)) (x*y) := by
  constructor
  · have h := ((ha.low.mul hb.low).min (ha.low.mul hb.high)).min ((ha.high.mul hb.low).min (ha.high.mul hb.high))
    simpa [product] using h
  · have h := ((ha.low.mul hb.low).max (ha.low.mul hb.high)).max ((ha.high.mul hb.low).max (ha.high.mul hb.high))
    simpa [product] using h

theorem scale_tight {ι : Type*} (l : Filter ι) (q : ℚ) (a : ι → Interval) (x : ℝ)
    (ha : Tight l a x) : Tight l (fun n => scale q (a n)) (q*x) :=
  product_tight l _ _ _ _ (const_tight l q) ha

theorem square_tight {ι : Type*} (l : Filter ι) (a : ι → Interval) (x : ℝ)
    (ha : Tight l a x) : Tight l (fun n => square (a n)) (x^2) := by
  have h := product_tight l a a x x ha ha
  constructor
  · have hh := (tendsto_const_nhds (x := (0:ℝ))).max h.low
    simpa [square,pow_two,max_eq_right (mul_self_nonneg x)] using hh
  · simpa only [square,pow_two] using h.high

theorem positive_inv_tight {ι : Type*} (l : Filter ι) (a : ι → Interval) (x : ℝ)
    (ha : Tight l a x) (hx : 0 < x) : Tight l (fun n => positiveInv (a n)) (1/x) := by
  constructor
  · have hh := (tendsto_const_nhds (x := (1:ℝ))).div ha.high hx.ne'
    change Tendsto (fun n => (1:ℝ)/((a n).hi:ℝ)) l (𝓝 (1/x)) at hh
    simpa only [positiveInv,Rat.cast_div,Rat.cast_one] using hh
  · have hh := (tendsto_const_nhds (x := (1:ℝ))).div ha.low hx.ne'
    change Tendsto (fun n => (1:ℝ)/((a n).lo:ℝ)) l (𝓝 (1/x)) at hh
    simpa only [positiveInv,Rat.cast_div,Rat.cast_one] using hh

theorem eventual_positive {ι : Type*} (l : Filter ι) (a : ι → Interval) (x : ℝ)
    (ha : Tight l a x) (hx : 0 < x) : ∀ᶠ n in l, 0 < (a n).lo := by
  filter_upwards [ha.low.eventually (Ioi_mem_nhds hx)] with n hn
  exact_mod_cast hn

theorem pi_tight : Tight atTop AdaptivePi.enclosure Real.pi := by
  apply tight_of_width atTop _ (fun _ => Real.pi) _ tendsto_const_nhds
  · exact Eventually.of_forall AdaptivePi.enclosure_sound
  · exact AdaptivePi.width_limit

/-- Every small-argument Taylor enclosure has a width bounded uniformly by
    4/(n+1)!, including when its rational argument varies with precision. -/
theorem small_exp_width (q : ℚ) (n : ℕ) (hq : |q| ≤ 1) :
    0 ≤ (width (smallExp q n):ℝ) ∧ (width (smallExp q n):ℝ) ≤ 4/((n+1).factorial:ℝ) := by
  have hn := width_nonneg _ _ (small_exp_sound q n hq)
  refine ⟨by exact_mod_cast hn,?_⟩
  have hq' : |(q:ℝ)| ≤ 1 := by exact_mod_cast hq
  have hp : |(q:ℝ)|^(n+1) ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hq' (n+1)
  have hf : 0 < ((n+1).factorial:ℝ) := by positivity
  have hnr : 0 < ((n:ℝ)+1) := by positivity
  have he : |(q:ℝ)|^(n+1)*((n:ℝ)+2)/(((n+1).factorial:ℝ)*((n:ℝ)+1)) ≤ 2/((n+1).factorial:ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hf hnr) hf]
    have hn0 : (0:ℝ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ ((n:ℝ)+2)*((n+1).factorial:ℝ) by positivity),mul_nonneg hn0 hf.le]
  unfold width smallExp
  dsimp only
  push_cast
  have hm := le_max_right (0:ℝ) ((∑ k ∈ Finset.range (n+1), (q:ℝ)^k/(k.factorial:ℝ)) -
    |(q:ℝ)|^(n+1)*((n:ℝ)+2)/(((n+1).factorial:ℝ)*((n:ℝ)+1)))
  calc
    _ ≤ 2*(|(q:ℝ)|^(n+1)*((n:ℝ)+2)/(((n+1).factorial:ℝ)*((n:ℝ)+1))) := by linarith only [hm]
    _ ≤ 2*(2/((n+1).factorial:ℝ)) := by gcongr
    _ = _ := by ring

theorem small_exp_tight {ι : Type*} (l : Filter ι) (q : ι → ℚ) (n : ι → ℕ) (x : ℝ)
    (hq : Tendsto (fun j => (q j:ℝ)) l (𝓝 x)) (hn : Tendsto n l atTop)
    (hb : ∀ᶠ j in l, |q j| ≤ 1) : Tight l (fun j => smallExp (q j) (n j)) (Real.exp x) := by
  have ht := ((FloorSemiring.tendsto_pow_div_factorial_atTop (1:ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul (4:ℝ)
  have hlim : Tendsto (fun k : ℕ => 4/((k+1).factorial:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,div_eq_mul_inv] using ht
  apply tight_of_width l _ (fun j => Real.exp (q j:ℝ)) _ (Real.continuous_exp.continuousAt.tendsto.comp hq)
  · filter_upwards [hb] with j hj using small_exp_sound _ _ hj
  · apply squeeze_zero' _ _ (hlim.comp hn)
    · filter_upwards [hb] with j hj using (small_exp_width _ _ hj).1
    · filter_upwards [hb] with j hj using (small_exp_width _ _ hj).2

/-- Use a fixed integer reduction scale across the entire bounded domain,
    avoiding discontinuous changes of scale at a cell boundary. -/
def fixedExpPoint (k : ℕ) (q : ℚ) (n : ℕ) : Interval :=
  let b := smallExp (q/(k:ℚ)) n
  ⟨b.lo^k,b.hi^k⟩

theorem fixed_exp_point_sound (k : ℕ) (q : ℚ) (n : ℕ) (hk : 0 < k) (hq : |q| ≤ k) :
    Encloses (fixedExpPoint k q n) (Real.exp q) := by
  have hkq : (0:ℚ) < k := by exact_mod_cast hk
  have h : |q/(k:ℚ)| ≤ 1 := by rwa [abs_div,abs_of_pos hkq,div_le_iff₀ hkq,one_mul]
  have he := small_exp_sound (q/(k:ℚ)) n h
  have hl : 0 ≤ ((smallExp (q/(k:ℚ)) n).lo:ℝ) := by
    unfold smallExp
    dsimp only
    push_cast
    exact le_max_left _ _
  have hh : Real.exp (q:ℝ) = Real.exp ((q/(k:ℚ):ℚ):ℝ)^k := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  rw [hh]
  unfold fixedExpPoint Encloses
  dsimp only
  push_cast
  exact ⟨by simpa only [Rat.cast_div,Rat.cast_natCast] using pow_le_pow_left₀ hl he.1 k,
    by simpa only [Rat.cast_div,Rat.cast_natCast] using pow_le_pow_left₀ (Real.exp_pos _).le he.2 k⟩

theorem fixed_exp_point_tight {ι : Type*} (l : Filter ι) (k : ℕ) (q : ι → ℚ) (n : ι → ℕ) (x : ℝ)
    (hk : 0 < k) (hq : Tendsto (fun j => (q j:ℝ)) l (𝓝 x)) (hn : Tendsto n l atTop)
    (hb : ∀ᶠ j in l, |q j| ≤ k) : Tight l (fun j => fixedExpPoint k (q j) (n j)) (Real.exp x) := by
  have hkq : (0:ℚ) < k := by exact_mod_cast hk
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have ht := small_exp_tight l (fun j => q j/(k:ℚ)) n (x/(k:ℝ)) (by simpa only [Rat.cast_div,Rat.cast_natCast] using hq.div_const (k:ℝ)) hn (by
    filter_upwards [hb] with j hj
    rwa [abs_div,abs_of_pos hkq,div_le_iff₀ hkq,one_mul])
  have he : Real.exp (x/(k:ℝ))^k = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  exact ⟨by simpa only [fixedExpPoint,Rat.cast_pow,he] using ht.low.pow k,
    by simpa only [fixedExpPoint,Rat.cast_pow,he] using ht.high.pow k⟩

end AxiomADResearch.IntervalConvergence
