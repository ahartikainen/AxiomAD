module
public import IntervalConvergence
public import Mathlib.Topology.Sequences

@[expose] public section

namespace AxiomADResearch.AdaptiveGrid
open Filter Set RationalQuadrature IntervalConvergence
open scoped Topology BigOperators
set_option maxHeartbeats 800000

/-- The actual scale-count selection in expPoint is allowed to jump at an
    integer. A finite cover by fixed-scale computations proves convergence
    even there. -/
theorem exp_point_tight {ι : Type*} (l : Filter ι) (q : ι → ℚ) (n : ι → ℕ) (x : ℝ)
    (hq : Tendsto (fun j => (q j:ℝ)) l (𝓝 x)) (hn : Tendsto n l atTop) :
    Tight l (fun j => expPoint (q j) (n j)) (Real.exp x) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (|x|+1)
  let k := fun j => ⌈|q j|⌉₊+1
  have hk : ∀ j, 0 < k j ∧ |q j| ≤ k j := by
    intro j
    constructor
    · dsimp [k]; omega
    · dsimp [k]
      push_cast
      linarith [Nat.le_ceil |q j|]
  have hb : ∀ᶠ j in l, k j ∈ Finset.range (K+2) := by
    filter_upwards [hq.abs.eventually (Iio_mem_nhds (show |x| < (K:ℝ) by linarith))] with j hj
    have hj' : |q j| ≤ (K:ℚ) := by exact_mod_cast hj.le
    have hceil := Nat.ceil_le.mpr hj'
    simp only [Finset.mem_range,k]
    omega
  have hcase (m : ℕ) : Tight (l ⊓ 𝓟 {j | k j=m}) (fun j => expPoint (q j) (n j)) (Real.exp x) := by
    by_cases hm : 0 < m
    · have hbound : ∀ᶠ j in l ⊓ 𝓟 {j | k j=m}, |q j| ≤ m := by
        rw [eventually_inf_principal]
        exact Eventually.of_forall (fun j hj => by rw [← show k j=m from hj]; exact (hk j).2)
      have ht := fixed_exp_point_tight (l ⊓ 𝓟 {j | k j=m}) m q n x hm (hq.mono_left inf_le_left) (hn.mono_left inf_le_left) hbound
      have he : ∀ᶠ j in l ⊓ 𝓟 {j | k j=m}, fixedExpPoint m (q j) (n j) = expPoint (q j) (n j) := by
        rw [eventually_inf_principal]
        exact Eventually.of_forall (fun j hj => by rw [← show k j=m from hj]; rfl)
      exact ⟨ht.low.congr' (he.mono (fun _ h => congrArg (fun b : Interval => (b.lo:ℝ)) h)),
        ht.high.congr' (he.mono (fun _ h => congrArg (fun b : Interval => (b.hi:ℝ)) h))⟩
    · have he : (l ⊓ 𝓟 {j | k j=m}) = ⊥ := by
        have hs : {j | k j=m} = ∅ := by
          ext j
          simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
          intro h
          exact hm (h ▸ (hk j).1)
        simp [hs]
      rw [he]
      exact ⟨tendsto_bot,tendsto_bot⟩
  constructor <;> rw [Metric.tendsto_nhds] <;> intro e he
  · have hh : ∀ᶠ j in l, ∀ m ∈ Finset.range (K+2), k j=m → dist ((expPoint (q j) (n j)).lo:ℝ) (Real.exp x) < e := by
      rw [eventually_all_finset]
      intro m _
      exact eventually_inf_principal.mp (Metric.tendsto_nhds.mp (hcase m).low e he)
    filter_upwards [hb,hh] with j hj hj' using hj' (k j) hj rfl
  · have hh : ∀ᶠ j in l, ∀ m ∈ Finset.range (K+2), k j=m → dist ((expPoint (q j) (n j)).hi:ℝ) (Real.exp x) < e := by
      rw [eventually_all_finset]
      intro m _
      exact eventually_inf_principal.mp (Metric.tendsto_nhds.mp (hcase m).high e he)
    filter_upwards [hb,hh] with j hj hj' using hj' (k j) hj rfl

theorem exp_interval_tight {ι : Type*} (l : Filter ι) (a : ι → Interval) (n : ι → ℕ) (x : ℝ)
    (ha : Tight l a x) (hn : Tendsto n l atTop) : Tight l (fun j => expInterval (a j) (n j)) (Real.exp x) :=
  ⟨(exp_point_tight l _ n x ha.low hn).low,(exp_point_tight l _ n x ha.high hn).high⟩

def cell (n i : ℕ) : Interval := ⟨(i:ℚ)/(n+1:ℕ),((i+1:ℕ):ℚ)/(n+1:ℕ)⟩

theorem cell_width (n i : ℕ) : (width (cell n i):ℝ) = 1/((n:ℝ)+1) := by
  unfold width cell
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem cell_low_mem (n i : ℕ) (hi : i < n+1) : ((cell n i).lo:ℝ) ∈ Icc 0 1 := by
  unfold cell
  push_cast
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    exact_mod_cast hi.le

theorem grid_width_eq (n : ℕ) (f : Interval → Interval) :
    width (grid n f) = (∑ i ∈ Finset.range (n+1), width (f (cell n i)))/(n+1:ℕ) := by
  unfold width grid cell
  dsimp only
  rw [← sub_div,Finset.sum_sub_distrib]

theorem grid_width_le (n : ℕ) (f : Interval → Interval) (e : ℚ)
    (he : ∀ i < n+1, width (f (cell n i)) ≤ e) : width (grid n f) ≤ e := by
  rw [grid_width_eq]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), e := Finset.sum_le_sum (fun i hi => he i (Finset.mem_range.mp hi))
    _ = _ := by simp [mul_comm]

/-- Consistency of an interval extension, tested along every shrinking
    sequence of boxes and increasing precision, implies uniform cell-width
    convergence on the compact quadrature domain. -/
def Consistent (f : ℕ → Interval → Interval) (g : ℝ → ℝ) : Prop :=
  ∀ (ns : ℕ → ℕ) (b : ℕ → Interval) (x : ℝ), Tendsto ns atTop atTop → Tight atTop b x →
    Tight atTop (fun j => f (ns j) (b j)) (g x)

theorem uniform_cell_width (f : ℕ → Interval → Interval) (g : ℝ → ℝ) (hf : Consistent f g)
    (e : ℚ) (he : 0 < e) : ∀ᶠ n in atTop, ∀ i < n+1, width (f n (cell n i)) ≤ e := by
  by_contra h
  have hh : ∀ N : ℕ, ∃ n ≥ N, ∃ i < n+1, e < width (f n (cell n i)) := by
    simpa only [eventually_atTop,not_exists,not_forall,not_le,not_imp,exists_prop] using h
  choose ns hns is his hbad using hh
  have hnt : Tendsto ns atTop atTop := tendsto_atTop_mono hns tendsto_id
  obtain ⟨x,_,φ,hφ,hlo⟩ := isCompact_Icc.tendsto_subseq (x := fun j => ((cell (ns j) (is j)).lo:ℝ)) (fun j => cell_low_mem _ _ (his j))
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hnc : Tendsto (ns ∘ φ) atTop atTop := hnt.comp hφt
  let b := fun j => cell (ns (φ j)) (is (φ j))
  have hw : Tendsto (fun j => (width (b j):ℝ)) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hnc
    simpa only [b,cell_width,Function.comp_def] using ht
  have hbt : Tight atTop b x := by
    refine ⟨hlo,?_⟩
    have heq : (fun j => ((b j).hi:ℝ)) = fun j => ((b j).lo:ℝ)+(width (b j):ℝ) := by
      funext j
      unfold width
      push_cast
      ring
    rw [heq]
    change Tendsto (fun j => ((b j).lo:ℝ)) atTop (𝓝 x) at hlo
    simpa only [add_zero] using hlo.add hw
  have ht := tight_width atTop _ _ (hf (ns ∘ φ) b x hnc hbt)
  have he' : (0:ℝ) < e := by exact_mod_cast he
  obtain ⟨j,hj⟩ := (ht.eventually (Iio_mem_nhds he')).exists
  have hh' : (e:ℝ) < (width (f (ns (φ j)) (b j)):ℝ) := by exact_mod_cast hbad (φ j)
  exact (not_lt_of_ge hh'.le) hj

theorem grid_width_limit (f : ℕ → Interval → Interval) (g : ℝ → ℝ) (hf : Consistent f g)
    (hs : ∀ n b t, Encloses b t → Encloses (f n b) (g t)) (hg : Continuous g) :
    Tendsto (fun n => (width (grid n (f n)):ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨e,he0,heε⟩ := exists_rat_btwn hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_cell_width f g hf e (by exact_mod_cast he0))
  refine ⟨N,fun n hn => ?_⟩
  have hlo := width_nonneg _ _ (grid_sound n (f n) g hg (hs n))
  have hhi := grid_width_le n (f n) e (hN n hn)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by exact_mod_cast hlo)]
  exact (show (width (grid n (f n)):ℝ) ≤ e from by exact_mod_cast hhi).trans_lt heε

theorem grid_tight (f : ℕ → Interval → Interval) (g : ℝ → ℝ) (hf : Consistent f g)
    (hs : ∀ n b t, Encloses b t → Encloses (f n b) (g t)) (hg : Continuous g) :
    Tight atTop (fun n => grid n (f n)) (∫ t in (0:ℝ)..1, g t) := by
  apply tight_of_width atTop _ (fun _ => ∫ t in (0:ℝ)..1, g t) _ tendsto_const_nhds
  · exact Eventually.of_forall (fun n => grid_sound n (f n) g hg (hs n))
  · exact grid_width_limit f g hf hs hg

end AxiomADResearch.AdaptiveGrid
