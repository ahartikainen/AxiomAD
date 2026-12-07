module
public import SeriesTailCertificates
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace AxiomADResearch.RationalQuadrature
open scoped BigOperators Topology
open Filter Set MeasureTheory

structure Interval where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

def Encloses (b : Interval) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def point (x : ℚ) : Interval := ⟨x,x⟩
def plus (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Interval) : Interval := ⟨-a.hi,-a.lo⟩

theorem point_sound (x : ℚ) : Encloses (point x) x := by simp [Encloses,point]

theorem plus_sound (a b : Interval) (x y : ℝ) (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (plus a b) (x+y) := by
  unfold Encloses plus at *
  push_cast
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem neg_sound (a : Interval) (x : ℝ) (ha : Encloses a x) : Encloses (neg a) (-x) := by
  unfold Encloses neg at *
  push_cast
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩

def product (a b : Interval) : Interval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

theorem product_sound (a b : Interval) (x y : ℝ) (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (product a b) (x*y) := by
  unfold product Encloses
  push_cast
  have low (z : ℝ) : min (z*(b.lo : ℝ)) (z*(b.hi : ℝ)) ≤ z*y := by
    by_cases hz : 0 ≤ z
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hb.1 hz)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb.2 (le_of_not_ge hz))
  have high (z : ℝ) : z*y ≤ max (z*(b.lo : ℝ)) (z*(b.hi : ℝ)) := by
    by_cases hz : 0 ≤ z
    · exact (mul_le_mul_of_nonneg_left hb.2 hz).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hb.1 (le_of_not_ge hz)).trans (le_max_left _ _)
  by_cases hy : 0 ≤ y
  · exact ⟨(min_le_left _ _).trans ((low _).trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans ((high _).trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((low _).trans (mul_le_mul_of_nonpos_right ha.2 (le_of_not_ge hy))),
      (mul_le_mul_of_nonpos_right ha.1 (le_of_not_ge hy)).trans ((high _).trans (le_max_left _ _))⟩


def scale (q : ℚ) (a : Interval) : Interval := product (point q) a

theorem scale_sound (q : ℚ) (a : Interval) (x : ℝ) (ha : Encloses a x) :
    Encloses (scale q a) (q*x) := product_sound _ _ _ _ (point_sound q) ha

/-- Squaring produces a nonnegative lower endpoint even if the input spans zero. -/
def square (a : Interval) : Interval :=
  ⟨max 0 (product a a).lo,(product a a).hi⟩

theorem square_sound (a : Interval) (x : ℝ) (ha : Encloses a x) : Encloses (square a) (x^2) := by
  have h := product_sound a a x x ha ha
  unfold Encloses at h ⊢
  unfold square
  push_cast
  rw [pow_two]
  exact ⟨max_le (mul_self_nonneg _) h.1,h.2⟩

def inv (a : Interval) : Option Interval := if 0 < a.lo then some ⟨1/a.hi,1/a.lo⟩ else none

theorem inv_sound (a b : Interval) (x : ℝ) (ha : Encloses a x) (h : inv a = some b) :
    0 < x ∧ Encloses b (1/x) := by
  unfold inv at h
  split at h
  next hp =>
    cases h
    have hl : 0 < (a.lo:ℝ) := by exact_mod_cast hp
    have hx := hl.trans_le ha.1
    refine ⟨hx,?_⟩
    unfold Encloses
    push_cast
    exact ⟨one_div_le_one_div_of_le hx ha.2,one_div_le_one_div_of_le hl ha.1⟩
  next _ => contradiction

/-- Total reciprocal for a denominator proved to have a positive lower bound. -/
def positiveInv (a : Interval) : Interval := ⟨1/a.hi,1/a.lo⟩

theorem positive_inv_sound (a : Interval) (x : ℝ) (ha : Encloses a x) (hp : 0 < a.lo) :
    Encloses (positiveInv a) (1/x) := (inv_sound a _ x ha (by simp [inv,hp,positiveInv])).2

def smallExp (x : ℚ) (n : ℕ) : Interval :=
  let c := ∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℚ)
  let e := |x|^(n+1)*((n+2:ℕ):ℚ)/(((n+1).factorial:ℚ)*((n+1:ℕ):ℚ))
  ⟨max 0 (c-e),c+e⟩

theorem small_exp_sound (x : ℚ) (n : ℕ) (hx : |x| ≤ 1) : Encloses (smallExp x n) (Real.exp x) := by
  have h : |(x:ℝ)| ≤ 1 := by exact_mod_cast hx
  have he := Real.exp_bound h (n := n+1) (by omega)
  rw [abs_le] at he
  simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,← mul_div_assoc,show (n:ℝ)+1+1 = n+2 by ring] at he
  unfold smallExp Encloses
  dsimp only
  push_cast
  constructor
  · apply max_le (Real.exp_pos _).le
    linarith [he.1]
  · linarith [he.2]

def expPoint (x : ℚ) (n : ℕ) : Interval :=
  let k := ⌈|x|⌉₊+1
  let b := smallExp (x/(k:ℚ)) n
  ⟨b.lo^k,b.hi^k⟩

theorem exp_point_sound (x : ℚ) (n : ℕ) : Encloses (expPoint x n) (Real.exp x) := by
  let k := ⌈|x|⌉₊+1
  have hk : 0 < k := by dsimp [k]; omega
  have hkq : (0:ℚ) < k := by exact_mod_cast hk
  have h : |x/(k:ℚ)| ≤ 1 := by
    rw [abs_div,abs_of_pos hkq,div_le_iff₀ hkq,one_mul]
    dsimp [k]
    push_cast
    linarith [Nat.le_ceil |x|]
  have he := small_exp_sound (x/(k:ℚ)) n h
  have hl : 0 ≤ ((smallExp (x/(k:ℚ)) n).lo:ℝ) := by
    unfold smallExp
    dsimp only
    push_cast
    exact le_max_left _ _
  have hh : Real.exp (x:ℝ) = Real.exp ((x/(k:ℚ):ℚ):ℝ)^k := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  rw [hh]
  change (((smallExp (x/(k:ℚ)) n).lo^k:ℚ):ℝ) ≤ _ ∧ _ ≤ (((smallExp (x/(k:ℚ)) n).hi^k:ℚ):ℝ)
  push_cast
  constructor
  · simpa only [Rat.cast_div,Rat.cast_natCast] using pow_le_pow_left₀ hl he.1 k
  · simpa only [Rat.cast_div,Rat.cast_natCast] using pow_le_pow_left₀ (Real.exp_pos _).le he.2 k

def expInterval (a : Interval) (n : ℕ) : Interval :=
  ⟨(expPoint a.lo n).lo,(expPoint a.hi n).hi⟩

theorem exp_interval_sound (a : Interval) (n : ℕ) (x : ℝ) (ha : Encloses a x) :
    Encloses (expInterval a n) (Real.exp x) :=
  ⟨(exp_point_sound a.lo n).1.trans (Real.exp_le_exp.mpr ha.1),
    (Real.exp_le_exp.mpr ha.2).trans (exp_point_sound a.hi n).2⟩

def piInterval : Interval := ⟨314159265358979323846/10^20,314159265358979323847/10^20⟩

theorem pi_sound : Encloses piInterval Real.pi := by
  unfold Encloses piInterval
  constructor
  · have h := Real.pi_gt_d20.le
    norm_num at h ⊢
    exact h
  · have h := Real.pi_lt_d20.le
    norm_num at h ⊢
    exact h

/-- Integrate rational boxes over a uniform grid of n+1 cells. -/
def grid (n : ℕ) (f : Interval → Interval) : Interval :=
  let N := n+1
  let cells := fun i : ℕ => f ⟨(i:ℚ)/N,((i+1:ℕ):ℚ)/N⟩
  ⟨(∑ i ∈ Finset.range N, (cells i).lo)/N,(∑ i ∈ Finset.range N, (cells i).hi)/N⟩

theorem grid_sound (n : ℕ) (f : Interval → Interval) (g : ℝ → ℝ)
    (hg : Continuous g) (hf : ∀ b t, Encloses b t → Encloses (f b) (g t)) :
    Encloses (grid n f) (∫ t in (0:ℝ)..1, g t) := by
  let N := n+1
  let a : ℕ → ℝ := fun i => (i:ℝ)/N
  let cells : ℕ → Interval := fun i => f ⟨(i:ℚ)/N,((i+1:ℕ):ℚ)/N⟩
  have hp : (0:ℝ) < N := by dsimp [N]; positivity
  have ha (i : ℕ) : a i ≤ a (i+1) := by dsimp [a]; gcongr; omega
  have hlen (i : ℕ) : a (i+1)-a i = 1/(N:ℝ) := by dsimp [a]; push_cast; ring
  have hb (i : ℕ) (t : ℝ) (ht : t ∈ Icc (a i) (a (i+1))) : Encloses (cells i) (g t) := by
    apply hf
    unfold Encloses
    push_cast
    simpa [a] using ht
  have hlo (i : ℕ) : ((cells i).lo:ℝ)/(N:ℝ) ≤ ∫ t in a i..a (i+1), g t := by
    have he := intervalIntegral.integral_mono_on (ha i)
      (continuous_const.intervalIntegrable (μ := volume) (a i) (a (i+1)))
      (hg.intervalIntegrable (μ := volume) (a i) (a (i+1)))
      (fun t ht => (hb i t ht).1)
    rw [intervalIntegral.integral_const,smul_eq_mul,hlen] at he
    simpa [div_eq_mul_inv,mul_comm] using he
  have hhi (i : ℕ) : (∫ t in a i..a (i+1), g t) ≤ ((cells i).hi:ℝ)/(N:ℝ) := by
    have he := intervalIntegral.integral_mono_on (ha i)
      (hg.intervalIntegrable (μ := volume) (a i) (a (i+1)))
      (continuous_const.intervalIntegrable (μ := volume) (a i) (a (i+1)))
      (fun t ht => (hb i t ht).2)
    rw [intervalIntegral.integral_const,smul_eq_mul,hlen] at he
    simpa [div_eq_mul_inv,mul_comm] using he
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
    (fun k _ => hg.intervalIntegrable (μ := volume) (a k) (a (k+1)))
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a N = 1 := by simp [a,hp.ne']
  rw [h0,h1] at hsum
  unfold grid Encloses
  dsimp only
  push_cast
  rw [← hsum,Finset.sum_div,Finset.sum_div]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    simpa [cells,N] using hlo i
  · apply Finset.sum_le_sum
    intro i _
    simpa [cells,N] using hhi i

end AxiomADResearch.RationalQuadrature
