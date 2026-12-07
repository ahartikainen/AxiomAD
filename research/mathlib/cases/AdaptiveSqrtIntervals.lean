module
public import IntervalConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace AxiomADResearch.AdaptiveSqrtIntervals
open RationalQuadrature IntervalConvergence Filter Set
open scoped Topology
set_option maxHeartbeats 600000

def step (q : ℚ) (b : Interval) : Interval :=
  let m := (b.lo+b.hi)/2
  if m^2 ≤ q then ⟨m,b.hi⟩ else ⟨b.lo,m⟩

theorem step_sound (q : ℚ) (b : Interval) (hq : 0 ≤ q) (hb : Encloses b (Real.sqrt q)) (hl : 0 ≤ b.lo) :
    Encloses (step q b) (Real.sqrt q) ∧ 0 ≤ (step q b).lo ∧ width (step q b) = width b/2 := by
  have hw : b.lo ≤ b.hi := by exact_mod_cast hb.1.trans hb.2
  have hm : 0 ≤ (b.lo+b.hi)/2 := by linarith
  have hqr : (0:ℝ) ≤ q := by exact_mod_cast hq
  have hs := Real.sq_sqrt hqr
  have hr := Real.sqrt_nonneg (q:ℝ)
  unfold step
  dsimp only
  split
  next h =>
    have he : (((b.lo+b.hi)/2:ℚ):ℝ) ≤ Real.sqrt q := by
      have h' : (((b.lo+b.hi)/2:ℚ):ℝ)^2 ≤ (q:ℝ) := by exact_mod_cast h
      have hm' : (0:ℝ) ≤ (((b.lo+b.hi)/2:ℚ):ℝ) := by exact_mod_cast hm
      nlinarith only [h',hs,hm',hr]
    exact ⟨⟨he,hb.2⟩,hm,by unfold width; dsimp; ring⟩
  next h =>
    have he : Real.sqrt q ≤ (((b.lo+b.hi)/2:ℚ):ℝ) := by
      have h' : (q:ℝ) < (((b.lo+b.hi)/2:ℚ):ℝ)^2 := by exact_mod_cast lt_of_not_ge h
      have hm' : (0:ℝ) ≤ (((b.lo+b.hi)/2:ℚ):ℝ) := by exact_mod_cast hm
      nlinarith only [h',hs,hm',hr]
    exact ⟨⟨hb.1,he⟩,hl,by unfold width; dsimp; ring⟩

def refineSqrt (q : ℚ) : ℕ → Interval → Interval
  | 0,b => b
  | n+1,b => refineSqrt q n (step q b)

theorem refine_sound (q : ℚ) (n : ℕ) (b : Interval) (hq : 0 ≤ q) (hb : Encloses b (Real.sqrt q)) (hl : 0 ≤ b.lo) :
    Encloses (refineSqrt q n b) (Real.sqrt q) ∧ 0 ≤ (refineSqrt q n b).lo ∧ width (refineSqrt q n b) = width b/2^n := by
  induction n generalizing b with
  | zero => simp [refineSqrt,hb,hl]
  | succ n ih =>
    obtain ⟨hs,hp,hw⟩ := step_sound q b hq hb hl
    obtain ⟨he,hl',hw'⟩ := ih (step q b) hs hp
    refine ⟨he,hl',?_⟩
    rw [refineSqrt,hw',hw,pow_succ]
    ring

def sqrtPoint (q : ℚ) (n : ℕ) : Interval := refineSqrt q n ⟨0,max 1 q⟩

theorem sqrt_point_sound (q : ℚ) (n : ℕ) (hq : 0 ≤ q) :
    Encloses (sqrtPoint q n) (Real.sqrt q) ∧ 0 ≤ (sqrtPoint q n).lo ∧ width (sqrtPoint q n) = max 1 q/2^n := by
  have hqr : (0:ℝ) ≤ q := by exact_mod_cast hq
  have h : Encloses ⟨0,max 1 q⟩ (Real.sqrt q) := by
    unfold Encloses
    push_cast
    refine ⟨Real.sqrt_nonneg _,?_⟩
    have hs := Real.sq_sqrt hqr
    have hr := Real.sqrt_nonneg (q:ℝ)
    rcases le_or_gt (q:ℝ) 1 with hq | hq
    · rw [max_eq_left hq]
      nlinarith
    · rw [max_eq_right hq.le]
      nlinarith
  simpa [sqrtPoint,width] using refine_sound q n ⟨0,max 1 q⟩ hq h (by norm_num)

theorem sqrt_point_tight {ι : Type*} (l : Filter ι) (q : ι → ℚ) (n : ι → ℕ) (x : ℝ)
    (hq : Tendsto (fun j => (q j:ℝ)) l (𝓝 x)) (hn : Tendsto n l atTop) (hb : ∀ᶠ j in l, 0 ≤ q j) :
    Tight l (fun j => sqrtPoint (q j) (n j)) (Real.sqrt x) := by
  apply tight_of_width l _ (fun j => Real.sqrt (q j:ℝ)) _ (Real.continuous_sqrt.continuousAt.tendsto.comp hq)
  · filter_upwards [hb] with j hj using (sqrt_point_sound _ _ hj).1
  · have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)).comp hn)
    have ht := ((tendsto_const_nhds (x := (1:ℝ))).max hq).mul hlim
    have he : ∀ᶠ j in l, (max 1 (q j:ℝ))*(1/2:ℝ)^(n j) = (width (sqrtPoint (q j) (n j)):ℝ) := by
      filter_upwards [hb] with j hj
      rw [(sqrt_point_sound _ _ hj).2.2]
      push_cast
      simp only [div_eq_mul_inv,one_mul,inv_pow]
    exact (by simpa only [mul_zero,Function.comp_def] using ht : Tendsto (fun j => max 1 (q j:ℝ)*(1/2:ℝ)^(n j)) l (𝓝 0)).congr' he

def sqrtInterval (b : Interval) (n : ℕ) : Interval := ⟨(sqrtPoint (max 0 b.lo) n).lo,(sqrtPoint (max 0 b.hi) n).hi⟩

theorem sqrt_interval_sound (b : Interval) (n : ℕ) (x : ℝ) (hb : Encloses b x) (hx : 0 ≤ x) :
    Encloses (sqrtInterval b n) (Real.sqrt x) := by
  have hl := (sqrt_point_sound (max 0 b.lo) n (le_max_left _ _)).1
  have hu := (sqrt_point_sound (max 0 b.hi) n (le_max_left _ _)).1
  refine ⟨hl.1.trans (Real.sqrt_le_sqrt ?_), (Real.sqrt_le_sqrt ?_).trans hu.2⟩
  · push_cast
    exact max_le hx hb.1
  · push_cast
    exact hb.2.trans (le_max_right _ _)

theorem sqrt_interval_tight {ι : Type*} (l : Filter ι) (a : ι → Interval) (n : ι → ℕ) (x : ℝ)
    (ha : Tight l a x) (hn : Tendsto n l atTop) (hx : 0 ≤ x) :
    Tight l (fun j => sqrtInterval (a j) (n j)) (Real.sqrt x) := by
  have hl : Tendsto (fun j => ((max 0 (a j).lo:ℚ):ℝ)) l (𝓝 x) := by
    simpa [max_eq_right hx] using (tendsto_const_nhds (x := (0:ℝ))).max ha.low
  have hu : Tendsto (fun j => ((max 0 (a j).hi:ℚ):ℝ)) l (𝓝 x) := by
    simpa [max_eq_right hx] using (tendsto_const_nhds (x := (0:ℝ))).max ha.high
  exact ⟨(sqrt_point_tight l _ n x hl hn (Eventually.of_forall (fun _ => le_max_left _ _))).low,
    (sqrt_point_tight l _ n x hu hn (Eventually.of_forall (fun _ => le_max_left _ _))).high⟩

end AxiomADResearch.AdaptiveSqrtIntervals
