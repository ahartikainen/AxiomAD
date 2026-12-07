import GeneralGammaDerivatives
import ScalarJetAlgebra
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.ZPow

namespace AxiomADResearch.HigherPolygamma
open GammaDerivativeCertificates GeneralGammaDerivatives GeneralGammaCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates ScalarJetAlgebra
open Real Set Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1500000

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

def powerSeriesFull (p : ℕ) (x : ℚ) (n : ℕ) : Option Bounds :=
  if 2 ≤ p ∧ 0 < x ∧ 1 < x+n then
    let s : ℚ := ∑ i ∈ Finset.range n, 1/(x+i)^p
    some ⟨s,s+(1/(x+n)^(p-2))*(1/(x+n-1))⟩
  else none

theorem power_series_full_sound (p : ℕ) (x : ℚ) (n : ℕ) (b : Bounds)
    (h : powerSeriesFull p x n = some b) : 2 ≤ p ∧ 0 < x ∧ b.encloses (powerSeries p (x:ℝ)) := by
  unfold powerSeriesFull at h
  split at h
  next hx =>
    simp only [Option.some.injEq] at h
    subst b
    have hp : 0 < (x:ℝ) := by exact_mod_cast hx.2.1
    have hy : 1 < (x:ℝ)+n := by exact_mod_cast hx.2.2
    refine ⟨hx.1,hx.2.1,?_⟩
    unfold Bounds.encloses
    push_cast
    rw [power_series_shift p _ hx.1 hp n]
    exact ⟨le_add_of_nonneg_right (power_series_nonneg _ _ (by positivity)),add_le_add_right (power_series_tail p _ hx.1 hy) _⟩
  next _ => contradiction

def polyFull (m : ℕ) (x : ℚ) (n : ℕ) : Option Bounds :=
  if 1 ≤ m then (powerSeriesFull (m+1) x n).map (fun b => scale b ((-1:ℚ)^(m+1)*(m.factorial:ℚ))) else none

theorem poly_full_sound (m : ℕ) (x : ℚ) (n : ℕ) (b : Bounds)
    (h : polyFull m x n = some b) : 1 ≤ m ∧ 0 < x ∧ b.encloses (poly m (x:ℝ)) := by
  unfold polyFull at h
  split at h
  next hm =>
    cases he : powerSeriesFull (m+1) x n <;> simp [he] at h
    next a =>
      subst b
      obtain ⟨_,hx,ha⟩ := power_series_full_sound _ _ _ _ he
      refine ⟨hm,hx,?_⟩
      have hb := scale_sound a ((-1:ℚ)^(m+1)*(m.factorial:ℚ)) _ ha
      simpa [poly] using hb
  next _ => contradiction

end AxiomADResearch.HigherPolygamma
