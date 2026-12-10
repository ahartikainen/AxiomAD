import NativeRoundedArithmeticProof
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Independent real interval calculus for rounded AD. These lemmas establish
    the mathematical enclosure rules, not the native word-level interval
    implementation or the chronological Rust traversal. -/
namespace AxiomADResearch.RoundedSsaIntervals
open NativeBinary64Rounding NativeRoundedArithmeticProof
set_option autoImplicit false
set_option maxHeartbeats 1000000

structure Bounds where
  lo : ℝ
  hi : ℝ

abbrev Contains (b : Bounds) (x : ℝ) : Prop := b.lo ≤ x ∧ x ≤ b.hi

/-- A nearest rounding cannot lie more than a neighboring representable
    point away on the lower side. No assumption on relative error or
    normality is required. -/
theorem nearest_lower (x r l : ℝ) (hl : l < r) (h : |x-r| ≤ |x-l|) : l ≤ x := by
  by_contra! hbad
  rw [abs_of_nonpos (by linarith : x-r≤0), abs_of_nonpos (by linarith : x-l≤0)] at h
  linarith

theorem nearest_upper (x r u : ℝ) (hu : r < u) (h : |x-r| ≤ |x-u|) : x ≤ u := by
  by_contra! hbad
  rw [abs_of_nonneg (by linarith : 0≤x-r), abs_of_nonneg (by linarith : 0≤x-u)] at h
  linarith

/-- Connect the padding principle to the existing nearest-even magnitude
    contract, including subnormals and the zero magnitude. For finite
    padding, the successor must also remain a finite word. -/
theorem nearest_magnitude_neighbors (x : ℝ) (k : Nat) (h : nearestExtended x k)
    (hk : k+1 < infinityIndex) :
    (indexMagnitude (k-1) : ℝ) ≤ x ∧ x ≤ (indexMagnitude (k+1) : ℝ) := by
  refine ⟨?_,?_⟩
  · by_cases hz : k=0
    · subst k
      have he : indexMagnitude (0-1)=0 := by decide
      rw [he]; exact h.1
    · have hp : k-1<k := by omega
      have hm : (indexMagnitude (k-1) : ℝ) < indexMagnitude k := by exact_mod_cast index_strictMono hp
      exact nearest_lower _ _ _ hm (h.2.2 (k-1) (by omega)).1
  · have hm : (indexMagnitude k : ℝ) < indexMagnitude (k+1) := by exact_mod_cast index_strictMono (Nat.lt_succ_self k)
    exact nearest_upper _ _ _ hm (h.2.2 (k+1) (by omega)).1

theorem widen_contains (b w : Bounds) (x : ℝ) (h : Contains b x)
    (hl : w.lo ≤ b.lo) (hu : b.hi ≤ w.hi) : Contains w x := ⟨hl.trans h.1,h.2.trans hu⟩

noncomputable def add (a b : Bounds) : Bounds := ⟨a.lo+b.lo,a.hi+b.hi⟩
noncomputable def sub (a b : Bounds) : Bounds := ⟨a.lo-b.hi,a.hi-b.lo⟩
noncomputable def neg (a : Bounds) : Bounds := ⟨-a.hi,-a.lo⟩

theorem add_contains (a b : Bounds) (x y : ℝ) (hx : Contains a x) (hy : Contains b y) :
    Contains (add a b) (x+y) := ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_contains (a b : Bounds) (x y : ℝ) (hx : Contains a x) (hy : Contains b y) :
    Contains (sub a b) (x-y) := ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_contains (a : Bounds) (x : ℝ) (hx : Contains a x) : Contains (neg a) (-x) :=
  ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

noncomputable def hull (x y : ℝ) : Bounds := ⟨min x y,max x y⟩
noncomputable def hull4 (w x y z : ℝ) : Bounds := ⟨min (min w x) (min y z),max (max w x) (max y z)⟩
noncomputable def mul (a b : Bounds) : Bounds := hull4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)

theorem scale_contains (a : Bounds) (x c : ℝ) (hx : Contains a x) :
    Contains (hull (a.lo*c) (a.hi*c)) (x*c) := by
  unfold Contains hull
  by_cases hc : 0≤c
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hc),
      (mul_le_mul_of_nonneg_right hx.2 hc).trans (le_max_right _ _)⟩
  · have hc' : c≤0 := le_of_lt (lt_of_not_ge hc)
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hc'),
      (mul_le_mul_of_nonpos_right hx.1 hc').trans (le_max_left _ _)⟩

theorem mul_contains (a b : Bounds) (x y : ℝ) (hx : Contains a x) (hy : Contains b y) : Contains (mul a b) (x*y) := by
  have h := scale_contains a x y hx
  have hl := scale_contains b y a.lo hy
  have hu := scale_contains b y a.hi hy
  rw [mul_comm b.lo a.lo,mul_comm b.hi a.lo,mul_comm y a.lo] at hl
  rw [mul_comm b.lo a.hi,mul_comm b.hi a.hi,mul_comm y a.hi] at hu
  unfold Contains hull at h hl hu
  unfold Contains mul hull4
  exact ⟨le_trans (le_min ((min_le_left _ _).trans hl.1) ((min_le_right _ _).trans hu.1)) h.1,
    h.2.trans (max_le (hl.2.trans (le_max_left _ _)) (hu.2.trans (le_max_right _ _)))⟩

noncomputable def reciprocal (a : Bounds) : Bounds := ⟨1/a.hi,1/a.lo⟩

theorem reciprocal_contains (a : Bounds) (x : ℝ) (hx : Contains a x)
    (hd : 0<a.lo ∨ a.hi<0) : Contains (reciprocal a) (1/x) := by
  rcases hd with h | h
  · exact ⟨one_div_le_one_div_of_le (h.trans_le hx.1) hx.2,one_div_le_one_div_of_le h hx.1⟩
  · exact ⟨one_div_le_one_div_of_neg_of_le h hx.2,one_div_le_one_div_of_neg_of_le (hx.2.trans_lt h) hx.1⟩

noncomputable def div (a b : Bounds) : Bounds := hull4 (a.lo/b.lo) (a.lo/b.hi) (a.hi/b.lo) (a.hi/b.hi)

theorem div_contains (a b : Bounds) (x y : ℝ) (hx : Contains a x) (hy : Contains b y)
    (hd : 0<b.lo ∨ b.hi<0) : Contains (div a b) (x/y) := by
  have h := mul_contains a (reciprocal b) x (1/y) hx (reciprocal_contains b y hy hd)
  unfold Contains mul reciprocal hull4 at h
  unfold Contains div hull4
  simpa only [one_div, div_eq_mul_inv,one_mul,min_comm (a.lo*b.hi⁻¹) (a.lo*b.lo⁻¹),min_comm (a.hi*b.hi⁻¹) (a.hi*b.lo⁻¹),
    max_comm (a.lo*b.hi⁻¹) (a.lo*b.lo⁻¹),max_comm (a.hi*b.hi⁻¹) (a.hi*b.lo⁻¹)] using h

noncomputable def sqrt (a : Bounds) : Bounds := ⟨Real.sqrt a.lo,Real.sqrt a.hi⟩

theorem sqrt_contains (a : Bounds) (x : ℝ) (hx : Contains a x) : Contains (sqrt a) (Real.sqrt x) :=
  ⟨Real.sqrt_le_sqrt hx.1,Real.sqrt_le_sqrt hx.2⟩

/-- Fused multiply-add is evaluated at all eight corners; this is the
    exact-real enclosure before the separate rounding/padding step. -/
noncomputable def fma (a b c : Bounds) : Bounds :=
  ⟨(hull4 (a.lo*b.lo+c.lo) (a.lo*b.hi+c.lo) (a.hi*b.lo+c.lo) (a.hi*b.hi+c.lo)).lo,
    (hull4 (a.lo*b.lo+c.hi) (a.lo*b.hi+c.hi) (a.hi*b.lo+c.hi) (a.hi*b.hi+c.hi)).hi⟩

theorem fma_contains (a b c : Bounds) (x y z : ℝ) (hx : Contains a x) (hy : Contains b y) (hz : Contains c z) :
    Contains (fma a b c) (x*y+z) := by
  have h := add_contains (mul a b) c (x*y) z (mul_contains a b x y hx hy) hz
  unfold Contains add mul hull4 at h
  unfold Contains fma hull4
  simpa only [←min_add_add_right,←max_add_add_right] using h

abbrev PairBounds := Bounds × Bounds
abbrev PairContains (a : PairBounds) (x : ℝ × ℝ) := Contains a.1 x.1 ∧ Contains a.2 x.2
noncomputable def pairAdd (a b : PairBounds) : PairBounds := (add a.1 b.1,add a.2 b.2)
noncomputable def pairMul (a b : PairBounds) : PairBounds := (mul a.1 b.1,add (mul a.2 b.1) (mul a.1 b.2))

theorem pair_add_contains (a b : PairBounds) (x y : ℝ×ℝ) (hx : PairContains a x) (hy : PairContains b y) :
    PairContains (pairAdd a b) (x.1+y.1,x.2+y.2) :=
  ⟨add_contains _ _ _ _ hx.1 hy.1,add_contains _ _ _ _ hx.2 hy.2⟩

theorem pair_mul_contains (a b : PairBounds) (x y : ℝ×ℝ) (hx : PairContains a x) (hy : PairContains b y) :
    PairContains (pairMul a b) (x.1*y.1,x.2*y.1+x.1*y.2) :=
  ⟨mul_contains _ _ _ _ hx.1 hy.1,add_contains _ _ _ _ (mul_contains _ _ _ _ hx.2 hy.1) (mul_contains _ _ _ _ hx.1 hy.2)⟩

/-- A single reverse accumulation of a seed and coefficient pair preserves
    both the adjoint and the directional adjoint enclosure. Repeated edges
    can reuse this lemma in the ordered sweep, independently of aliasing. -/
theorem reverse_edge_contains (a s c : PairBounds) (x y z : ℝ×ℝ)
    (ha : PairContains a x) (hs : PairContains s y) (hc : PairContains c z) :
    PairContains (pairAdd a (pairMul s c)) (x.1+y.1*z.1,x.2+(y.2*z.1+y.1*z.2)) :=
  pair_add_contains _ _ _ _ ha (pair_mul_contains _ _ _ _ hs hc)

/-- Output interval yields an absolute error bound even when the estimate
    has suffered cancellation and relative error is meaningless. -/
theorem absolute_error (b : Bounds) (x estimate : ℝ) (hx : Contains b x) (_he : Contains b estimate) :
    |x-estimate| ≤ max (estimate-b.lo) (b.hi-estimate) := by
  apply abs_le.mpr
  constructor
  · have h := le_max_left (estimate-b.lo) (b.hi-estimate)
    linarith [hx.1]
  · have h := le_max_right (estimate-b.lo) (b.hi-estimate)
    linarith [hx.2]

end AxiomADResearch.RoundedSsaIntervals
