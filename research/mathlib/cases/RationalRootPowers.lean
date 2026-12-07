module
public import AdaptiveGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace AxiomADResearch.RationalRootPowers
open RationalQuadrature IntervalConvergence Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

/-- Exact rational bisection of a nonnegative n-th root. No logarithmic
    approximation or singularity at the zero endpoint is needed. -/
def rootStep (d : ℕ) (q : ℚ) (b : Interval) : Interval :=
  let m := (b.lo+b.hi)/2
  if m^d ≤ q then ⟨m,b.hi⟩ else ⟨b.lo,m⟩

theorem root_step_sound (d : ℕ) (q : ℚ) (b : Interval) (hd : d ≠ 0) (hq : 0 ≤ q)
    (hb : Encloses b ((q:ℝ)^((d:ℝ)⁻¹))) (hl : 0 ≤ b.lo) :
    Encloses (rootStep d q b) ((q:ℝ)^((d:ℝ)⁻¹)) ∧ 0 ≤ (rootStep d q b).lo ∧
      width (rootStep d q b) = width b/2 := by
  have hw : b.lo ≤ b.hi := by exact_mod_cast hb.1.trans hb.2
  have hm : 0 ≤ (b.lo+b.hi)/2 := by linarith
  have hm' : (0:ℝ) ≤ (((b.lo+b.hi)/2:ℚ):ℝ) := by exact_mod_cast hm
  have hqr : (0:ℝ) ≤ q := by exact_mod_cast hq
  have hs := Real.rpow_inv_natCast_pow hqr hd
  have hr := Real.rpow_nonneg hqr ((d:ℝ)⁻¹)
  unfold rootStep
  dsimp only
  split
  next h =>
    have he : (((b.lo+b.hi)/2:ℚ):ℝ) ≤ (q:ℝ)^((d:ℝ)⁻¹) := by
      apply (pow_le_pow_iff_left₀ hm' hr hd).mp
      rw [hs]
      exact_mod_cast h
    exact ⟨⟨he,hb.2⟩,hm,by unfold width; dsimp; ring⟩
  next h =>
    have he : (q:ℝ)^((d:ℝ)⁻¹) ≤ (((b.lo+b.hi)/2:ℚ):ℝ) := by
      apply (pow_le_pow_iff_left₀ hr hm' hd).mp
      rw [hs]
      exact_mod_cast (le_of_lt (lt_of_not_ge h))
    exact ⟨⟨hb.1,he⟩,hl,by unfold width; dsimp; ring⟩

def refineRoot (d : ℕ) (q : ℚ) : ℕ → Interval → Interval
  | 0,b => b
  | n+1,b => refineRoot d q n (rootStep d q b)

theorem refine_root_sound (d : ℕ) (q : ℚ) (n : ℕ) (b : Interval) (hd : d ≠ 0) (hq : 0 ≤ q)
    (hb : Encloses b ((q:ℝ)^((d:ℝ)⁻¹))) (hl : 0 ≤ b.lo) :
    Encloses (refineRoot d q n b) ((q:ℝ)^((d:ℝ)⁻¹)) ∧ 0 ≤ (refineRoot d q n b).lo ∧
      width (refineRoot d q n b) = width b/2^n := by
  induction n generalizing b with
  | zero => simp [refineRoot,hb,hl]
  | succ n ih =>
    obtain ⟨hs,hp,hw⟩ := root_step_sound d q b hd hq hb hl
    obtain ⟨he,hl',hw'⟩ := ih (rootStep d q b) hs hp
    refine ⟨he,hl',?_⟩
    rw [refineRoot,hw',hw,pow_succ]
    ring

def rootPoint (d : ℕ) (q : ℚ) (n : ℕ) : Interval := refineRoot d q n ⟨0,max 1 q⟩

theorem root_point_sound (d : ℕ) (q : ℚ) (n : ℕ) (hd : d ≠ 0) (hq : 0 ≤ q) :
    Encloses (rootPoint d q n) ((q:ℝ)^((d:ℝ)⁻¹)) ∧ 0 ≤ (rootPoint d q n).lo ∧
      width (rootPoint d q n) = max 1 q/2^n := by
  have hqr : (0:ℝ) ≤ q := by exact_mod_cast hq
  have h : Encloses ⟨0,max 1 q⟩ ((q:ℝ)^((d:ℝ)⁻¹)) := by
    unfold Encloses
    push_cast
    refine ⟨Real.rpow_nonneg hqr _,?_⟩
    have hr := Real.rpow_nonneg hqr ((d:ℝ)⁻¹)
    apply (pow_le_pow_iff_left₀ hr (show 0 ≤ max 1 (q:ℝ) by positivity) hd).mp
    rw [Real.rpow_inv_natCast_pow hqr hd]
    exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hd)
  simpa [rootPoint,width] using refine_root_sound d q n ⟨0,max 1 q⟩ hd hq h (by norm_num)

theorem root_point_tight {ι : Type*} (l : Filter ι) (d : ℕ) (q : ι → ℚ) (n : ι → ℕ) (x : ℝ)
    (hd : d ≠ 0) (hq : Tendsto (fun j => (q j:ℝ)) l (𝓝 x)) (hn : Tendsto n l atTop)
    (hb : ∀ᶠ j in l, 0 ≤ q j) :
    Tight l (fun j => rootPoint d (q j) (n j)) (x^((d:ℝ)⁻¹)) := by
  apply tight_of_width l _ (fun j => (q j:ℝ)^((d:ℝ)⁻¹)) _
    ((Real.continuous_rpow_const (by positivity : 0 ≤ (d:ℝ)⁻¹)).continuousAt.tendsto.comp hq)
  · filter_upwards [hb] with j hj using (root_point_sound _ _ _ hd hj).1
  · have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)).comp hn)
    have ht := ((tendsto_const_nhds (x := (1:ℝ))).max hq).mul hlim
    have he : ∀ᶠ j in l, (max 1 (q j:ℝ))*(1/2:ℝ)^(n j) = (width (rootPoint d (q j) (n j)):ℝ) := by
      filter_upwards [hb] with j hj
      rw [(root_point_sound _ _ _ hd hj).2.2]
      push_cast
      simp only [div_eq_mul_inv,one_mul,inv_pow]
    exact (by simpa only [mul_zero,Function.comp_def] using ht : Tendsto (fun j => max 1 (q j:ℝ)*(1/2:ℝ)^(n j)) l (𝓝 0)).congr' he

/-- Nonnegative rational exponent m/d. Applying the root to q^m also
    defines the conventional constant 1 at m=0, including q=0. -/
def positivePowerPoint (m d : ℕ) (q : ℚ) (n : ℕ) : Interval := rootPoint d ((max 0 q)^m) n

theorem positive_power_point_sound (m d : ℕ) (q : ℚ) (n : ℕ) (hd : d ≠ 0) :
    Encloses (positivePowerPoint m d q n) ((max 0 (q:ℝ))^((m:ℝ)/d)) := by
  have h := (root_point_sound d ((max 0 q)^m) n hd (by positivity)).1
  unfold positivePowerPoint
  rw [div_eq_mul_inv,Real.rpow_natCast_mul (by positivity)]
  push_cast at h
  exact h

theorem positive_power_point_tight {ι : Type*} (l : Filter ι) (m d : ℕ) (q : ι → ℚ) (n : ι → ℕ) (x : ℝ)
    (hd : d ≠ 0) (hq : Tendsto (fun j => (q j:ℝ)) l (𝓝 x)) (hn : Tendsto n l atTop) :
    Tight l (fun j => positivePowerPoint m d (q j) (n j)) ((max 0 x)^((m:ℝ)/d)) := by
  unfold positivePowerPoint
  rw [div_eq_mul_inv,Real.rpow_natCast_mul (by positivity)]
  apply root_point_tight l d _ _ _ hd _ hn (Eventually.of_forall (fun _ => by positivity))
  push_cast
  exact ((tendsto_const_nhds (x := (0:ℝ))).max hq).pow m

def positivePower (m d : ℕ) (b : Interval) (n : ℕ) : Interval :=
  ⟨(positivePowerPoint m d b.lo n).lo,(positivePowerPoint m d b.hi n).hi⟩

theorem positive_power_sound (m d : ℕ) (b : Interval) (n : ℕ) (x : ℝ) (hd : d ≠ 0) (hb : Encloses b x) :
    Encloses (positivePower m d b n) ((max 0 x)^((m:ℝ)/d)) := by
  have hl := positive_power_point_sound m d b.lo n hd
  have hu := positive_power_point_sound m d b.hi n hd
  exact ⟨hl.1.trans (Real.rpow_le_rpow (by positivity) (max_le_max_left 0 hb.1) (by positivity)),
    (Real.rpow_le_rpow (by positivity) (max_le_max_left 0 hb.2) (by positivity)).trans hu.2⟩

theorem positive_power_tight {ι : Type*} (l : Filter ι) (m d : ℕ) (b : ι → Interval) (n : ι → ℕ) (x : ℝ)
    (hd : d ≠ 0) (hb : Tight l b x) (hn : Tendsto n l atTop) :
    Tight l (fun j => positivePower m d (b j) (n j)) ((max 0 x)^((m:ℝ)/d)) :=
  ⟨(positive_power_point_tight l m d _ n x hd hb.low hn).low,
    (positive_power_point_tight l m d _ n x hd hb.high hn).high⟩

/-- Rational exponent magnitude from its normalized numerator and denominator. -/
theorem exponent_magnitude (e : ℚ) : (e.num.natAbs:ℝ)/(e.den:ℝ) = |(e:ℝ)| := by
  rw [Rat.cast_def,abs_div,abs_of_nonneg (by positivity : 0 ≤ (e.den:ℝ))]
  have h : (e.num.natAbs:ℝ) = |(e.num:ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [h]

def powMagnitude (e : ℚ) (b : Interval) (n : ℕ) : Interval :=
  positivePower e.num.natAbs e.den b n

theorem pow_magnitude_sound (e : ℚ) (b : Interval) (n : ℕ) (x : ℝ) (hb : Encloses b x) :
    Encloses (powMagnitude e b n) ((max 0 x)^|(e:ℝ)|) := by
  unfold powMagnitude
  rw [← exponent_magnitude e]
  exact positive_power_sound _ _ _ _ _ e.den_nz hb

theorem pow_magnitude_tight {ι : Type*} (l : Filter ι) (e : ℚ) (b : ι → Interval) (n : ι → ℕ) (x : ℝ)
    (hb : Tight l b x) (hn : Tendsto n l atTop) : Tight l (fun j => powMagnitude e (b j) (n j)) ((max 0 x)^|(e:ℝ)|) := by
  rw [← exponent_magnitude e]
  exact positive_power_tight _ _ _ _ _ _ e.den_nz hb hn

def clipLower (floor : ℚ) (b : Interval) : Interval := ⟨max floor b.lo,max floor b.hi⟩

def clipUnit (b : Interval) : Interval := ⟨min 1 (max 0 b.lo),min 1 (max 0 b.hi)⟩

theorem clip_lower_sound (floor : ℚ) (b : Interval) (x : ℝ) (hb : Encloses b x) :
    Encloses (clipLower floor b) (max (floor:ℝ) x) := by
  unfold clipLower Encloses
  push_cast
  exact ⟨max_le_max_left _ hb.1,max_le_max_left _ hb.2⟩

theorem clip_lower_tight {ι : Type*} (l : Filter ι) (floor : ℚ) (b : ι → Interval) (x : ℝ)
    (hb : Tight l b x) : Tight l (fun i => clipLower floor (b i)) (max (floor:ℝ) x) :=
  ⟨by simpa only [clipLower,Rat.cast_max] using tendsto_const_nhds.max hb.low,
   by simpa only [clipLower,Rat.cast_max] using tendsto_const_nhds.max hb.high⟩

theorem clip_unit_sound (b : Interval) (x : ℝ) (hb : Encloses b x) :
    Encloses (clipUnit b) (min 1 (max 0 x)) := by
  unfold clipUnit Encloses
  push_cast
  exact ⟨min_le_min_left _ (max_le_max_left _ hb.1),min_le_min_left _ (max_le_max_left _ hb.2)⟩

theorem clip_unit_tight {ι : Type*} (l : Filter ι) (b : ι → Interval) (x : ℝ) (hb : Tight l b x) :
    Tight l (fun i => clipUnit (b i)) (min 1 (max 0 x)) :=
  ⟨by simpa only [clipUnit,Rat.cast_min,Rat.cast_max,Rat.cast_one,Rat.cast_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).min ((tendsto_const_nhds (x := (0:ℝ))).max hb.low),
   by simpa only [clipUnit,Rat.cast_min,Rat.cast_max,Rat.cast_one,Rat.cast_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).min ((tendsto_const_nhds (x := (0:ℝ))).max hb.high)⟩

/-- Signed exponent on a base bounded below by a strictly positive rational.
    For negative exponents take the exact reciprocal of the base enclosure,
    rather than inverting a possibly zero lower bound of a coarse root. -/
def signedPower (e floor : ℚ) (b : Interval) (n : ℕ) : Interval :=
  let a := clipLower floor b
  if e < 0 then powMagnitude e (positiveInv a) n else powMagnitude e a n

theorem signed_power_sound (e floor : ℚ) (b : Interval) (n : ℕ) (x : ℝ) (hf : 0 < floor)
    (hb : Encloses b x) : Encloses (signedPower e floor b n) ((max (floor:ℝ) x)^(e:ℝ)) := by
  have h := clip_lower_sound floor b x hb
  have hp : 0 < (max (floor:ℝ) x) := lt_of_lt_of_le (by exact_mod_cast hf) (le_max_left _ _)
  unfold signedPower
  dsimp only
  split
  next he =>
    have he' : (e:ℝ) < 0 := by exact_mod_cast he
    have hi := positive_inv_sound _ _ h (hf.trans_le (le_max_left _ _))
    have hh := pow_magnitude_sound e _ n _ hi
    rw [abs_of_neg he',max_eq_right (by positivity : 0 ≤ 1/max (floor:ℝ) x),one_div,
      Real.inv_rpow hp.le,Real.rpow_neg hp.le,inv_inv] at hh
    exact hh
  next he =>
    have he' : 0 ≤ (e:ℝ) := by exact_mod_cast le_of_not_gt he
    simpa only [abs_of_nonneg he',max_eq_right hp.le] using pow_magnitude_sound e _ n _ h

theorem signed_power_tight {ι : Type*} (l : Filter ι) (e floor : ℚ) (b : ι → Interval) (n : ι → ℕ) (x : ℝ)
    (hf : 0 < floor) (hb : Tight l b x) (hn : Tendsto n l atTop) :
    Tight l (fun j => signedPower e floor (b j) (n j)) ((max (floor:ℝ) x)^(e:ℝ)) := by
  have h := clip_lower_tight l floor b x hb
  have hp : 0 < (max (floor:ℝ) x) := lt_of_lt_of_le (by exact_mod_cast hf) (le_max_left _ _)
  by_cases he : e < 0
  · have he' : (e:ℝ) < 0 := by exact_mod_cast he
    have hi := positive_inv_tight l _ _ h hp
    have hh := pow_magnitude_tight l e _ n _ hi hn
    rw [abs_of_neg he',max_eq_right (by positivity : 0 ≤ 1/max (floor:ℝ) x),one_div,
      Real.inv_rpow hp.le,Real.rpow_neg hp.le,inv_inv] at hh
    simpa only [signedPower,he,ite_true] using hh
  · have he' : 0 ≤ (e:ℝ) := by exact_mod_cast le_of_not_gt he
    simpa only [signedPower,he,ite_false,abs_of_nonneg he',max_eq_right hp.le] using pow_magnitude_tight l e _ n _ h hn

/-- A signed power with a caller-proved strictly positive interval. -/
def signedPositive (e : ℚ) (b : Interval) (n : ℕ) : Interval :=
  if e < 0 then powMagnitude e (positiveInv b) n else powMagnitude e b n

theorem signed_positive_sound (e : ℚ) (b : Interval) (n : ℕ) (x : ℝ)
    (hp : 0 < b.lo) (hb : Encloses b x) : Encloses (signedPositive e b n) (x^(e:ℝ)) := by
  have hx : 0 < x := lt_of_lt_of_le (by exact_mod_cast hp) hb.1
  unfold signedPositive
  split
  next he =>
    have he' : (e:ℝ) < 0 := by exact_mod_cast he
    have hh := pow_magnitude_sound e _ n _ (positive_inv_sound _ _ hb hp)
    rw [abs_of_neg he',max_eq_right (by positivity : 0 ≤ 1/x),one_div,
      Real.inv_rpow hx.le,Real.rpow_neg hx.le,inv_inv] at hh
    exact hh
  next he =>
    have he' : 0 ≤ (e:ℝ) := by exact_mod_cast le_of_not_gt he
    simpa only [abs_of_nonneg he',max_eq_right hx.le] using pow_magnitude_sound e _ n _ hb

theorem signed_positive_tight {ι : Type*} (l : Filter ι) (e : ℚ) (b : ι → Interval) (n : ι → ℕ) (x : ℝ)
    (hx : 0 < x) (hb : Tight l b x) (hn : Tendsto n l atTop) :
    Tight l (fun j => signedPositive e (b j) (n j)) (x^(e:ℝ)) := by
  by_cases he : e < 0
  · have he' : (e:ℝ) < 0 := by exact_mod_cast he
    have hh := pow_magnitude_tight l e _ n _ (positive_inv_tight l _ _ hb hx) hn
    rw [abs_of_neg he',max_eq_right (by positivity : 0 ≤ 1/x),one_div,
      Real.inv_rpow hx.le,Real.rpow_neg hx.le,inv_inv] at hh
    simpa only [signedPositive,he,ite_true] using hh
  · have he' : 0 ≤ (e:ℝ) := by exact_mod_cast le_of_not_gt he
    simpa only [signedPositive,he,ite_false,abs_of_nonneg he',max_eq_right hx.le] using pow_magnitude_tight l e _ n _ hb hn

end AxiomADResearch.RationalRootPowers
