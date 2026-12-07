module
public import GammaCalculusReference
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace AxiomADResearch.GammaIntervalReference
open GammaCalculusReference RationalLogBounds RationalQuadrature IntervalConvergence ScalarJetReference
open Real Set Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1500000

-- The Euler-product bound is ported from round 19. The interval-input
-- algorithms below are new, and never assume Gamma itself is monotone.
theorem lgamma_shift (x : ℝ) (hx : 0 < x) (m : ℕ) :
    lgamma (x+m) = lgamma x + ∑ i ∈ Finset.range m, Real.log (x+i) :=
  Real.BohrMollerup.f_add_nat_eq (fun hy => lgamma_step _ hy) hx m

theorem gamma_seq_bounds (x : ℝ) (n : ℕ) (hx : 0 < x) (h1 : x ≤ 1) (hn : 0 < n) :
    Real.BohrMollerup.logGammaSeq x n ≤ lgamma x ∧
      lgamma x ≤ Real.BohrMollerup.logGammaSeq x n + x/n := by
  have hzero : lgamma 1 = 0 := by simp [lgamma]
  have he : ∀ {y : ℝ}, 0 < y → lgamma (y+1) = lgamma y + Real.log y := fun hy => lgamma_step _ hy
  have hconv : ConvexOn ℝ (Ioi 0) lgamma := Real.convexOn_log_Gamma
  have hl := Real.BohrMollerup.ge_logGammaSeq hconv (@he) hx hn.ne'
  have hu := Real.BohrMollerup.le_logGammaSeq hconv (@he) hx h1 n
  rw [hzero,zero_add] at hl hu
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) hnp.ne'] at hlog
  have hratio : ((n : ℝ)+1)/n-1 = 1/n := by field_simp; ring
  rw [hratio] at hlog
  have hh := mul_le_mul_of_nonneg_left hlog hx.le
  refine ⟨hl,?_⟩
  linarith only [hu,hh,show x*(1/(n : ℝ)) = x/n by ring]

def rising (x : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (x+i)

theorem rising_pos (x : ℚ) (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  unfold rising
  apply Finset.prod_pos
  intro i _
  positivity

theorem log_rising (x : ℚ) (hx : 0 < x) (n : ℕ) :
    Real.log (rising x n : ℝ) = ∑ i ∈ Finset.range n, Real.log ((x : ℝ)+i) := by
  unfold rising
  push_cast
  apply Real.log_prod
  intro i _
  have : 0 < (x : ℝ) := by exact_mod_cast hx
  positivity

/-- Split x into r+m with r in (0,1]. This handles integer boundaries
    without selecting a singular base point. The reference cost is linear
    in m+n, so callers should impose their own resource budget. -/
def gammaShift (x : ℚ) : ℕ := ⌈x-1⌉₊

theorem gamma_shift_range (x : ℚ) (hx : 0 < x) :
    0 < x-gammaShift x ∧ x-gammaShift x ≤ 1 := by
  unfold gammaShift
  constructor
  · by_cases h : 0 ≤ x-1
    · have hlt := Nat.ceil_lt_add_one h
      linarith
    · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge h),Nat.cast_zero,sub_zero]
      exact hx
  · have h := Nat.le_ceil (x-1)
    linarith

/-- Single exact rational product ratio combines the recurrence and the
    Euler product before the logarithm is evaluated. -/
def gammaRatio (r : ℚ) (m n : ℕ) : ℚ :=
  (n.factorial : ℚ)*rising r m/rising r (n+1)

theorem gamma_ratio_log (r : ℚ) (m n : ℕ) (hr : 0 < r) :
    Real.log (gammaRatio r m n : ℝ) = Real.log (n.factorial : ℝ) +
      (∑ i ∈ Finset.range m, Real.log ((r : ℝ)+i)) -
      ∑ i ∈ Finset.range (n+1), Real.log ((r : ℝ)+i) := by
  have hp (k : ℕ) : 0 < (rising r k : ℝ) := by exact_mod_cast rising_pos r hr k
  unfold gammaRatio
  push_cast
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [Real.log_div (mul_pos hf (hp m)).ne' (hp _).ne',Real.log_mul hf.ne' (hp _).ne',log_rising r hr m,log_rising r hr (n+1)]


/-- Positive point reference. The caller checks x>0 and n>0. -/
def lgammaPoint (x : ℚ) (n order : ℕ) : Interval :=
  let m := gammaShift x
  let r := x-m
  let c := plus (scale r (logPoint n order)) (logPoint (gammaRatio r m n) order)
  ⟨c.lo,c.hi+r/n⟩

theorem lgamma_point_sound (x : ℚ) (n order : ℕ) (hx : 0 < x) (hn : 0 < n) :
    Encloses (lgammaPoint x n order) (lgamma x) := by
  let m := gammaShift x
  let r := x-m
  have hr : 0 < r ∧ r ≤ 1 := gamma_shift_range x hx
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr.1
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr.2
  have he := gamma_seq_bounds (r : ℝ) n hr' hr1 hn
  have hs := lgamma_shift (r : ℝ) hr' m
  have hxid : (r : ℝ)+(m : ℝ) = (x : ℝ) := by dsimp [r]; push_cast; ring
  rw [hxid] at hs
  have hlog := log_point_sound (n:ℚ) order (by exact_mod_cast hn)
  push_cast at hlog
  have hratio : 0 < gammaRatio r m n := by
    unfold gammaRatio
    exact div_pos (mul_pos (by positivity) (rising_pos r hr.1 m)) (rising_pos r hr.1 (n+1))
  have hb := log_point_sound _ order hratio
  rw [gamma_ratio_log r m n hr.1] at hb
  have hc := plus_sound _ _ _ _ (scale_sound r _ _ hlog) hb
  unfold Real.BohrMollerup.logGammaSeq at he
  change Encloses (⟨(plus (scale r (logPoint n order)) (logPoint (gammaRatio r m n) order)).lo,
    (plus (scale r (logPoint n order)) (logPoint (gammaRatio r m n) order)).hi+r/n⟩ : Interval) (lgamma x)
  unfold Encloses at hc ⊢
  dsimp only
  push_cast
  constructor <;> linarith only [hc.1,hc.2,he.1,he.2,hs]

def reciprocalSum (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1/(x+i)

def psiPoint (x : ℚ) (n order : ℕ) : Interval :=
  ⟨(logPoint (x+n-1) order).lo-reciprocalSum x n,
   (logPoint (x+n) order).hi-reciprocalSum x n⟩

theorem psi_point_sound (x : ℚ) (n order : ℕ) (hx : 0 < x) (hn : 0 < n) :
    Encloses (psiPoint x n order) (psi x) := by
  have hn' : 1 ≤ (n:ℚ) := by exact_mod_cast hn
  have hs := psi_shift_bounds (x:ℝ) (by exact_mod_cast hx) n hn
  have hl := log_point_sound (x+n-1) order (by linarith)
  have hu := log_point_sound (x+n) order (by positivity)
  unfold Encloses at hl hu ⊢
  simp only [psiPoint,reciprocalSum]
  push_cast at hl hu ⊢
  exact ⟨by linarith only [hs.1,hl.1],by linarith only [hs.2,hu.2]⟩

def powerPoint (p : ℕ) (x : ℚ) (n : ℕ) : Interval :=
  let s : ℚ := ∑ i ∈ Finset.range n, 1/(x+i)^p
  ⟨s,s+(1/(x+n)^(p-2))*(1/(x+n-1))⟩

theorem power_point_sound (p : ℕ) (x : ℚ) (n : ℕ) (hp : 2 ≤ p) (hx : 0 < x) (hn : 0 < n) :
    Encloses (powerPoint p x n) (powerSeries p x) := by
  have hxp : 0 < (x:ℝ) := by exact_mod_cast hx
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hy : 1 < (x:ℝ)+n := by linarith
  unfold powerPoint Encloses
  push_cast
  rw [power_series_shift p _ hp hxp n]
  exact ⟨le_add_of_nonneg_right (power_series_nonneg _ _ (by positivity)),add_le_add_right (power_series_tail p _ hp hy) _⟩

def psiPositive (a : Interval) (n order : ℕ) : Interval :=
  ⟨(psiPoint a.lo n order).lo,(psiPoint a.hi n order).hi⟩

theorem psi_positive_sound (a : Interval) (x : ℝ) (n order : ℕ) (ha : Encloses a x)
    (hp : 0 < a.lo) (hn : 0 < n) : Encloses (psiPositive a n order) (psi x) := by
  have hl : 0 < (a.lo:ℝ) := by exact_mod_cast hp
  have hx := hl.trans_le ha.1
  have hh : 0 < a.hi := by exact_mod_cast hx.trans_le ha.2
  exact ⟨(psi_point_sound a.lo n order hp hn).1.trans (psi_monotone hl hx ha.1),
    (psi_monotone hx (show 0 < (a.hi:ℝ) by exact_mod_cast hh) ha.2).trans (psi_point_sound a.hi n order hh hn).2⟩

def powerPositive (p : ℕ) (a : Interval) (n : ℕ) : Interval :=
  ⟨(powerPoint p a.hi n).lo,(powerPoint p a.lo n).hi⟩

theorem power_positive_sound (p : ℕ) (a : Interval) (x : ℝ) (n : ℕ) (ha : Encloses a x)
    (hp : 0 < a.lo) (hk : 2 ≤ p) (hn : 0 < n) : Encloses (powerPositive p a n) (powerSeries p x) := by
  have hl : 0 < (a.lo:ℝ) := by exact_mod_cast hp
  have hx := hl.trans_le ha.1
  have hh : 0 < a.hi := by exact_mod_cast hx.trans_le ha.2
  exact ⟨(power_point_sound p a.hi n hk hh hn).1.trans (power_series_antitone p hk hx (show 0 < (a.hi:ℝ) by exact_mod_cast hh) ha.2),
    (power_series_antitone p hk hl hx ha.1).trans (power_point_sound p a.lo n hk hp hn).2⟩

def polyPositive (k : ℕ) (a : Interval) (n : ℕ) : Interval :=
  scale ((-1:ℚ)^(k+1)*(k.factorial:ℚ)) (powerPositive (k+1) a n)

theorem poly_positive_sound (k : ℕ) (a : Interval) (x : ℝ) (n : ℕ) (ha : Encloses a x)
    (hp : 0 < a.lo) (hk : 1 ≤ k) (hn : 0 < n) : Encloses (polyPositive k a n) (poly k x) := by
  have h := scale_sound ((-1:ℚ)^(k+1)*(k.factorial:ℚ)) _ _ (power_positive_sound (k+1) a x n ha hp (by omega) hn)
  simpa [polyPositive,poly] using h

/-- Use a certified derivative over the whole interval, not endpoint-only
    Gamma evaluation, which fails around its interior minimum. -/
def lgammaPositive (a : Interval) (n order : ℕ) : Interval :=
  plus (lgammaPoint a.lo n order) (product (psiPositive a n order) ⟨0,a.hi-a.lo⟩)

theorem lgamma_positive_sound (a : Interval) (x : ℝ) (n order : ℕ) (ha : Encloses a x)
    (hp : 0 < a.lo) (hn : 0 < n) : Encloses (lgammaPositive a n order) (lgamma x) := by
  have hl : 0 < (a.lo:ℝ) := by exact_mod_cast hp
  have hstep : Encloses (⟨0,a.hi-a.lo⟩ : Interval) (x-(a.lo:ℝ)) := by
    unfold Encloses; push_cast; exact ⟨sub_nonneg.mpr ha.1,sub_le_sub_right ha.2 _⟩
  have hbase := lgamma_point_sound a.lo n order hp hn
  by_cases he : x = (a.lo:ℝ)
  · subst x
    have hd := psi_positive_sound a a.lo n order ha hp hn
    have h := plus_sound _ _ _ _ hbase (product_sound _ _ _ _ hd hstep)
    simpa [lgammaPositive] using h
  · have hlt : (a.lo:ℝ) < x := lt_of_le_of_ne ha.1 (Ne.symm he)
    obtain ⟨c,hc,hd⟩ := exists_deriv_eq_slope lgamma hlt
      (fun t ht => (lgamma_differentiable t (hl.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (lgamma_differentiable t (hl.trans ht.1)).differentiableWithinAt)
    have hca : Encloses a c := ⟨hc.1.le,hc.2.le.trans ha.2⟩
    have hprod := product_sound _ _ _ _ (psi_positive_sound a c n order hca hp hn) hstep
    have hv : psi c*(x-(a.lo:ℝ)) = lgamma x-lgamma a.lo := by
      rw [psi,hd]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr he)
    rw [hv] at hprod
    have h := plus_sound _ _ _ _ hbase hprod
    simpa [lgammaPositive] using h

/-- All shifts of an input interval must stay away from poles. The positive
    final shift, and every crossed factor, are checked independently. -/
def shiftGuard (a : Interval) (m : ℕ) : Bool :=
  decide (0 < a.lo+m ∧ ∀ i ∈ Finset.range m, 0 < a.lo+i ∨ a.hi+i < 0)

def shifted (a : Interval) (i : ℕ) : Interval := plus a (point i)

theorem shifted_sound (a : Interval) (x : ℝ) (i : ℕ) (ha : Encloses a x) :
    Encloses (shifted a i) (x+i) := by simpa [shifted] using plus_sound a (point i) x i ha (point_sound i)

theorem shift_guard_sound (a : Interval) (x : ℝ) (m : ℕ) (ha : Encloses a x)
    (h : shiftGuard a m = true) :
    0 < (shifted a m).lo ∧ 0 < x+m ∧ ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0 := by
  have hg := of_decide_eq_true h
  have hp : 0 < (shifted a m).lo := hg.1
  have hp' : 0 < ((shifted a m).lo:ℝ) := by exact_mod_cast hp
  refine ⟨hp,hp'.trans_le (shifted_sound a x m ha).1,?_⟩
  intro i hi
  exact excludes_zero_sound _ _ (shifted_sound a x i ha) (by unfold excludesZero; apply of_decide_eq_true at h; exact decide_eq_true (by simpa [shifted,plus,point] using hg.2 i hi))

def sumBoxes (f : ℕ → Interval) : ℕ → Interval
  | 0 => point 0
  | n+1 => plus (sumBoxes f n) (f n)

theorem sum_boxes_sound (f : ℕ → Interval) (g : ℕ → ℝ) (n : ℕ)
    (h : ∀ i ∈ Finset.range n, Encloses (f i) (g i)) :
    Encloses (sumBoxes f n) (∑ i ∈ Finset.range n,g i) := by
  induction n with
  | zero => simpa [sumBoxes] using point_sound 0
  | succ n ih =>
    rw [sumBoxes,Finset.sum_range_succ]
    exact plus_sound _ _ _ _ (ih fun i hi => h i (by simp at hi ⊢; omega)) (h n (by simp))

def prodBoxes (f : ℕ → Interval) : ℕ → Interval
  | 0 => point 1
  | n+1 => product (prodBoxes f n) (f n)

theorem prod_boxes_sound (f : ℕ → Interval) (g : ℕ → ℝ) (n : ℕ)
    (h : ∀ i ∈ Finset.range n, Encloses (f i) (g i)) :
    Encloses (prodBoxes f n) (∏ i ∈ Finset.range n,g i) := by
  induction n with
  | zero => simpa [prodBoxes] using point_sound 1
  | succ n ih =>
    rw [prodBoxes,Finset.prod_range_succ]
    exact product_sound _ _ _ _ (ih fun i hi => h i (by simp at hi ⊢; omega)) (h n (by simp))

def powBox (a : Interval) : ℕ → Interval
  | 0 => point 1
  | n+1 => product (powBox a n) a

theorem pow_box_sound (a : Interval) (x : ℝ) (ha : Encloses a x) (n : ℕ) : Encloses (powBox a n) (x^n) := by
  induction n with
  | zero => simpa [powBox] using point_sound 1
  | succ n ih => simpa only [powBox,pow_succ] using product_sound _ _ _ _ ih ha

def reciprocalFactors (a : Interval) (m p : ℕ) : Interval :=
  sumBoxes (fun i => powBox (positiveInv (shifted a i)) p) m

theorem reciprocal_factors_sound (a : Interval) (x : ℝ) (m p : ℕ) (ha : Encloses a x)
    (h : shiftGuard a m = true) :
    Encloses (reciprocalFactors a m p) (∑ i ∈ Finset.range m,1/(x+i)^p) := by
  have hg := of_decide_eq_true h
  apply sum_boxes_sound
  intro i hi
  have he := signed_inv_sound (shifted a i) _ (x+i) (shifted_sound a x i ha)
    (show signedInv (shifted a i) = some (positiveInv (shifted a i)) by
      simp [signedInv,excludesZero,shifted,plus,point,hg.2 i hi])
  simpa [one_div] using pow_box_sound _ _ he.2 p

/-- These internal expressions are guarded by the public entry points. -/
def psiShiftInterval (a : Interval) (m n order : ℕ) : Interval :=
  plus (psiPositive (shifted a m) n order) (neg (reciprocalFactors a m 1))

theorem psi_shift_interval_sound (a : Interval) (x : ℝ) (m n order : ℕ) (ha : Encloses a x)
    (h : shiftGuard a m = true) (hn : 0 < n) : Encloses (psiShiftInterval a m n order) (psi x) := by
  obtain ⟨hp,hx,hne⟩ := shift_guard_sound a x m ha h
  rw [psi_shift_general x m hx hne]
  have hc := reciprocal_factors_sound a x m 1 ha h
  simpa [psiShiftInterval,sub_eq_add_neg] using plus_sound _ _ _ _
    (psi_positive_sound _ _ n order (shifted_sound a x m ha) hp hn) (neg_sound _ _ (by simpa using hc))

def polyShiftInterval (k : ℕ) (a : Interval) (m n : ℕ) : Interval :=
  plus (polyPositive k (shifted a m) n)
    (scale ((-1:ℚ)^(k+1)*(k.factorial:ℚ)) (reciprocalFactors a m (k+1)))

theorem poly_shift_interval_sound (k : ℕ) (a : Interval) (x : ℝ) (m n : ℕ) (ha : Encloses a x)
    (h : shiftGuard a m = true) (hk : 1 ≤ k) (hn : 0 < n) : Encloses (polyShiftInterval k a m n) (polyActual k x) := by
  obtain ⟨hp,hx,hne⟩ := shift_guard_sound a x m ha h
  rw [poly_actual_shifted k m x hk hx hne]
  have hc := reciprocal_factors_sound a x m (k+1) ha h
  simpa [polyShiftInterval,shiftedPoly] using plus_sound _ _ _ _
    (poly_positive_sound k _ _ n (shifted_sound a x m ha) hp hk hn)
    (scale_sound ((-1:ℚ)^(k+1)*(k.factorial:ℚ)) _ _ hc)

def shiftProduct (a : Interval) (m : ℕ) : Interval := prodBoxes (shifted a) m

theorem shift_product_sound (a : Interval) (x : ℝ) (m : ℕ) (ha : Encloses a x) :
    Encloses (shiftProduct a m) (∏ i ∈ Finset.range m,(x+(i:ℝ))) :=
  by simpa [shiftProduct] using prod_boxes_sound (shifted a) (fun i => x+(i:ℝ)) m (fun i _ => shifted_sound a x i ha)

def lgammaShiftInterval (a : Interval) (m n order : ℕ) : Option Interval := do
  let absP ← absNonzero (shiftProduct a m)
  let lp ← logInterval absP order
  pure (plus (lgammaPositive (shifted a m) n order) (neg lp))

theorem lgamma_shift_interval_sound (a : Interval) (x : ℝ) (m n order : ℕ) (b : Interval)
    (ha : Encloses a x) (hg : shiftGuard a m = true) (hn : 0 < n)
    (h : lgammaShiftInterval a m n order = some b) : Encloses b (lgamma x) := by
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨hp',hx,hne⟩ := shift_guard_sound a x m ha hg
  obtain ⟨_,hprod,habs⟩ := abs_nonzero_sound (shiftProduct a m) p (∏ i ∈ Finset.range m,(x+(i:ℝ))) (shift_product_sound a x m ha) hp
  have hlog := (log_interval_sound p _ order l habs hl).2
  rw [Real.log_abs] at hlog
  have hv := plus_sound _ _ _ _ (lgamma_positive_sound _ _ n order (shifted_sound a x m ha) hp' hn) (neg_sound _ _ hlog)
  have he := gamma_shift_product x m hprod
  have hval : lgamma (x+m) + -Real.log (∏ i ∈ Finset.range m,(x+(i:ℝ))) = lgamma x := by
    unfold lgamma
    rw [he,Real.log_mul hprod (Real.Gamma_ne_zero (gamma_shift_nonpole x m hx hprod))]
    ring
  rwa [hval] at hv

def gammaShiftInterval (a : Interval) (m n order : ℕ) : Option Interval := do
  let p ← signedInv (shiftProduct a m)
  pure (product (expInterval (lgammaPositive (shifted a m) n order) order) p)

theorem gamma_shift_interval_sound (a : Interval) (x : ℝ) (m n order : ℕ) (b : Interval)
    (ha : Encloses a x) (hg : shiftGuard a m = true) (hn : 0 < n)
    (h : gammaShiftInterval a m n order = some b) : Encloses b (Real.Gamma x) := by
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨hp',hx,_⟩ := shift_guard_sound a x m ha hg
  obtain ⟨hprod,hinv⟩ := signed_inv_sound (shiftProduct a m) p (∏ i ∈ Finset.range m,(x+(i:ℝ))) (shift_product_sound a x m ha) hp
  have he := exp_interval_sound _ order _ (lgamma_positive_sound _ _ n order (shifted_sound a x m ha) hp' hn)
  rw [lgamma,Real.exp_log (Real.Gamma_pos_of_pos hx)] at he
  have hv := product_sound _ _ _ _ he hinv
  rw [gamma_shift_product x m hprod] at hv
  convert hv using 1
  field_simp [hprod]

/-- Public reference entry points. Guarded, resource-bounded evaluation;
    intervals may cross the minimum of Gamma but never a pole. -/
def lgammaIntervalJet (a : Interval) (m n order : ℕ) : Option (ScalarJet Interval) :=
  if shiftGuard a m && decide (0 < n) then do
    let v ← lgammaShiftInterval a m n order
    pure ⟨v,psiShiftInterval a m n order,polyShiftInterval 1 a m n⟩
  else none

theorem lgamma_interval_jet_sound (a : Interval) (x : ℝ) (m n order : ℕ)
    (b : ScalarJet Interval) (ha : Encloses a x) (h : lgammaIntervalJet a m n order = some b) :
    ∃ j, IsJet lgamma x j ∧ b.encloses j := by
  unfold lgammaIntervalJet at h
  split at h
  next hg =>
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨hg,hn⟩ := Bool.and_eq_true_iff.mp hg
    have hn' := of_decide_eq_true hn
    obtain ⟨_,hx,hne⟩ := shift_guard_sound a x m ha hg
    exact ⟨_,lgamma_actual_jet m x hx hne,lgamma_shift_interval_sound _ _ _ _ _ _ ha hg hn' hv,
      psi_shift_interval_sound _ _ _ _ _ ha hg hn',poly_shift_interval_sound _ _ _ _ _ ha hg (by decide) hn'⟩
  next _ => contradiction

def gammaIntervalJet (a : Interval) (m n order : ℕ) : Option (ScalarJet Interval) :=
  if shiftGuard a m && decide (0 < n) then do
    let v ← gammaShiftInterval a m n order
    let d := psiShiftInterval a m n order
    let t := polyShiftInterval 1 a m n
    pure ⟨v,product v d,product v (plus (square d) t)⟩
  else none

theorem gamma_interval_jet_sound (a : Interval) (x : ℝ) (m n order : ℕ)
    (b : ScalarJet Interval) (ha : Encloses a x) (h : gammaIntervalJet a m n order = some b) :
    ∃ j, IsJet Real.Gamma x j ∧ b.encloses j := by
  unfold gammaIntervalJet at h
  split at h
  next hg =>
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨hg,hn⟩ := Bool.and_eq_true_iff.mp hg
    have hn' := of_decide_eq_true hn
    obtain ⟨_,hx,hne⟩ := shift_guard_sound a x m ha hg
    have ev := gamma_shift_interval_sound _ _ _ _ _ _ ha hg hn' hv
    have ed := psi_shift_interval_sound a x m n order ha hg hn'
    have et := poly_shift_interval_sound 1 _ _ _ _ ha hg (by decide) hn'
    exact ⟨_,gamma_actual_jet m x hx hne,ev,product_sound _ _ _ _ ev ed,
      product_sound _ _ _ _ ev (plus_sound _ _ _ _ (square_sound _ _ ed) et)⟩
  next _ => contradiction

def psiIntervalJet (a : Interval) (m n order : ℕ) : Option (ScalarJet Interval) :=
  if shiftGuard a m && decide (0 < n) then
    some ⟨psiShiftInterval a m n order,polyShiftInterval 1 a m n,polyShiftInterval 2 a m n⟩
  else none

theorem psi_interval_jet_sound (a : Interval) (x : ℝ) (m n order : ℕ)
    (b : ScalarJet Interval) (ha : Encloses a x) (h : psiIntervalJet a m n order = some b) :
    ∃ j, IsJet psi x j ∧ b.encloses j := by
  unfold psiIntervalJet at h
  split at h
  next hg =>
    cases h
    obtain ⟨hg,hn⟩ := Bool.and_eq_true_iff.mp hg
    have hn' := of_decide_eq_true hn
    obtain ⟨_,hx,hne⟩ := shift_guard_sound a x m ha hg
    exact ⟨_,psi_actual_jet m x hx hne,psi_shift_interval_sound _ _ _ _ _ ha hg hn',
      poly_shift_interval_sound 1 _ _ _ _ ha hg (by decide) hn',poly_shift_interval_sound 2 _ _ _ _ ha hg (by decide) hn'⟩
  next _ => contradiction

def polyIntervalJet (k : ℕ) (a : Interval) (m n : ℕ) : Option (ScalarJet Interval) :=
  if shiftGuard a m && decide (0 < n ∧ 1 ≤ k) then
    some ⟨polyShiftInterval k a m n,polyShiftInterval (k+1) a m n,polyShiftInterval (k+2) a m n⟩
  else none

theorem poly_interval_jet_sound (k : ℕ) (a : Interval) (x : ℝ) (m n : ℕ)
    (b : ScalarJet Interval) (ha : Encloses a x) (h : polyIntervalJet k a m n = some b) :
    ∃ j, IsJet (polyActual k) x j ∧ b.encloses j := by
  unfold polyIntervalJet at h
  split at h
  next hg =>
    cases h
    obtain ⟨hg,hn⟩ := Bool.and_eq_true_iff.mp hg
    obtain ⟨hn',hk⟩ := of_decide_eq_true hn
    obtain ⟨_,hx,hne⟩ := shift_guard_sound a x m ha hg
    exact ⟨_,poly_actual_jet k m x hk hx hne,poly_shift_interval_sound _ _ _ _ _ ha hg hk hn',
      poly_shift_interval_sound _ _ _ _ _ ha hg (by omega) hn',poly_shift_interval_sound _ _ _ _ _ ha hg (by omega) hn'⟩
  next _ => contradiction

end AxiomADResearch.GammaIntervalReference
