import LogGammaCertificate
import SignedIntervalCertificates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace AxiomADResearch.WeightedProbabilityIntegrals
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open LogGammaCertificate Real Set MeasureTheory
open scoped BigOperators

/-- The singular power weight is integrated analytically, rather than sampled
    at the endpoint. This matters for shape parameters below one. -/
theorem power_weight_integral (a l r : ℝ) (ha : 0 < a) :
    (∫ t in l..r, t^(a-1)) = (r^a-l^a)/a := by
  rw [integral_rpow (Or.inl (by linarith : -1 < a-1)),sub_add_cancel]

def powerAt (x a : ℚ) (order : ℕ) : Option Bounds :=
  if x = 0 ∧ 0 < a then some ⟨0,0⟩ else powFull x a order

theorem power_at_sound (x a : ℚ) (order : ℕ) (b : Bounds) (h : powerAt x a order = some b) :
    b.encloses ((x:ℝ)^(a:ℝ)) := by
  unfold powerAt at h
  split at h
  next hx =>
    simp only [Option.some.injEq] at h
    subst b
    rw [hx.1,Rat.cast_zero,Real.zero_rpow (by exact_mod_cast hx.2.ne')]
    norm_num [Bounds.encloses]
  next _ => exact (pow_full_sound _ _ _ _ h).2

def powerMass (a l r : ℚ) (order : ℕ) : Option Bounds := do
  if 0 < a ∧ 0 ≤ l ∧ l ≤ r then
    let lo ← powerAt l a order
    let hi ← powerAt r a order
    pure (scale (add hi (neg lo)) (1/a))
  else none

theorem power_mass_sound (a l r : ℚ) (order : ℕ) (b : Bounds)
    (h : powerMass a l r order = some b) :
    0 < a ∧ 0 ≤ l ∧ l ≤ r ∧ b.encloses (∫ t in (l:ℝ)..(r:ℝ), t^((a:ℝ)-1)) := by
  unfold powerMass at h
  split at h
  next hx =>
    cases hl : powerAt l a order <;> simp [hl] at h
    next lo =>
      cases hr : powerAt r a order <;> simp [hr] at h
      next hi =>
        subst b
        have he := add_sound _ _ _ _ (power_at_sound _ _ _ _ hr) (neg_sound _ _ (power_at_sound _ _ _ _ hl))
        have hv := scale_sound _ (1/a) _ he
        push_cast at hv
        refine ⟨hx.1,hx.2.1,hx.2.2,?_⟩
        rw [power_weight_integral _ _ _ (by exact_mod_cast hx.1)]
        simpa only [one_div,sub_eq_add_neg,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hv
  next _ => contradiction

/-- Multiply an exact weight mass by the range of a continuous multiplier.
    No smoothness at the singular left endpoint of the weight is required. -/
theorem weighted_integral_bound (a l r low high : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hl : 0 ≤ l) (hr : l ≤ r)
    (hf : ContinuousOn f (Icc l r)) (hb : ∀ t ∈ Icc l r, low ≤ f t ∧ f t ≤ high) :
    low*(∫ t in l..r, t^(a-1)) ≤ (∫ t in l..r, t^(a-1)*f t) ∧
      (∫ t in l..r, t^(a-1)*f t) ≤ high*(∫ t in l..r, t^(a-1)) := by
  have hw : IntervalIntegrable (fun t : ℝ => t^(a-1)) volume l r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hm := hw.mul_continuousOn (by rwa [uIcc_of_le hr])
    (g := f)
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hr (hw.const_mul low) hm
    intro t ht
    rw [mul_comm low]
    exact mul_le_mul_of_nonneg_left (hb t ht).1 (Real.rpow_nonneg (hl.trans ht.1) _)
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hr hm (hw.const_mul high)
    intro t ht
    rw [mul_comm high]
    exact mul_le_mul_of_nonneg_left (hb t ht).2 (Real.rpow_nonneg (hl.trans ht.1) _)

/-- A nonnegative exact mass with a checked interval enclosure, multiplied by
    any multiplier range. The product interval encloses every endpoint
    product; hence also the weighted integral between them. -/
theorem weighted_product_sound (a l r : ℝ) (mass env : Bounds) (f : ℝ → ℝ)
    (ha : 0 < a) (hl : 0 ≤ l) (hr : l ≤ r)
    (hf : ContinuousOn f (Icc l r)) (hb : ∀ t ∈ Icc l r, env.encloses (f t))
    (hm : mass.encloses (∫ t in l..r, t^(a-1))) :
    (product mass env).encloses (∫ t in l..r, t^(a-1)*f t) := by
  have h := weighted_integral_bound a l r env.lo env.hi f ha hl hr hf hb
  have he : (env.lo:ℝ) ≤ env.hi := (hb l ⟨le_rfl,hr⟩).1.trans (hb l ⟨le_rfl,hr⟩).2
  have hlo := product_sound mass env _ (env.lo:ℝ) hm ⟨le_rfl,he⟩
  have hhi := product_sound mass env _ (env.hi:ℝ) hm ⟨he,le_rfl⟩
  exact ⟨hlo.1.trans (by simpa only [mul_comm] using h.1),
    (by simpa only [mul_comm] using h.2 : (∫ t in l..r, t^(a-1)*f t) ≤ _).trans hhi.2⟩

/-- A resource-bounded dyadic partition; the cell function is independently
    verified. On any failure the entire enclosure is rejected. -/
def splitIntegral (cell : ℚ → ℚ → Option Bounds) : ℕ → ℚ → ℚ → Option Bounds
  | 0, l, r => cell l r
  | n+1, l, r => do
      let a ← splitIntegral cell n l ((l+r)/2)
      let b ← splitIntegral cell n ((l+r)/2) r
      pure (add a b)

theorem split_integral_sound (cell : ℚ → ℚ → Option Bounds) (f : ℝ → ℝ) (lo hi : ℚ)
    (hcell : ∀ l r b, lo ≤ l → l ≤ r → r ≤ hi → cell l r = some b →
      b.encloses (∫ t in (l:ℝ)..(r:ℝ), f t))
    (hint : ∀ l r : ℚ, lo ≤ l → l ≤ r → r ≤ hi → IntervalIntegrable f volume (l:ℝ) (r:ℝ))
    (n : ℕ) (l r : ℚ) (b : Bounds) (hl : lo ≤ l) (hr : l ≤ r) (hu : r ≤ hi)
    (h : splitIntegral cell n l r = some b) : b.encloses (∫ t in (l:ℝ)..(r:ℝ), f t) := by
  induction n generalizing l r b with
  | zero => exact hcell _ _ _ hl hr hu h
  | succ n ih =>
    simp only [splitIntegral] at h
    cases ha : splitIntegral cell n l ((l+r)/2) <;> simp [ha] at h
    next a =>
      cases hb : splitIntegral cell n ((l+r)/2) r <;> simp [hb] at h
      next c =>
        subst b
        have hm : l ≤ (l+r)/2 := by linarith
        have hm' : (l+r)/2 ≤ r := by linarith
        have h1 := ih l ((l+r)/2) a hl hm (hm'.trans hu) ha
        have h2 := ih ((l+r)/2) r c (hl.trans hm) hm' hu hb
        have he := add_sound _ _ _ _ h1 h2
        rwa [intervalIntegral.integral_add_adjacent_intervals
          (hint _ _ hl hm (hm'.trans hu)) (hint _ _ (hl.trans hm) hm' hu)] at he

end AxiomADResearch.WeightedProbabilityIntegrals
