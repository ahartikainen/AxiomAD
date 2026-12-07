module
public import SeriesTailCertificates
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

@[expose] public section

namespace AxiomADResearch.HypergeometricSeriesCertificates
open SeriesTailCertificates
open scoped BigOperators

/-- The actual series term, computed with one multiplication by a rational ratio
    at each step. The checker below admits only positive denominator parameter. -/
def term {K : Type*} [Field K] (a b c z : K) : ℕ → K
  | 0 => 1
  | n+1 => term a b c z n * ((a+n)*(b+n)*z/((c+n)*(n+1)))

theorem cast_term (a b c z : ℚ) (n : ℕ) :
    ((term a b c z n : ℚ) : ℝ) = term (a:ℝ) (b:ℝ) (c:ℝ) (z:ℝ) n := by
  induction n with
  | zero => simp [term]
  | succ n ih => simp [term,ih]

theorem term_coefficient (a b c z : ℝ) (_hc : 0 < c) (n : ℕ) :
    term a b c z n = ordinaryHypergeometricCoefficient a b c n * z^n := by
  induction n with
  | zero => simp [term,ordinaryHypergeometricCoefficient]
  | succ n ih =>
    rw [term, ih]
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      ascPochhammer_succ_eval,pow_succ,mul_inv_rev,div_eq_mul_inv]
    ring

theorem value_eq_series (a b c z : ℝ) (hc : 0 < c) :
    ordinaryHypergeometric (𝔸 := ℝ) a b c z = ∑' n, term a b c z n := by
  rw [ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  rw [term_coefficient _ _ _ _ hc]
  simp [ordinaryHypergeometricCoefficient,smul_eq_mul]

/-- Uniform rational majorant for the entire tail, not just its first ratio. -/
def ratio {K : Type*} [Field K] [LinearOrder K] (a b z : K) (N : ℕ) : K :=
  (1+|a|/(N:K))*(1+|b|/(N:K))*|z|

theorem ratio_nonneg (a b z : ℝ) (N : ℕ) : 0 ≤ ratio a b z N := by
  unfold ratio
  positivity

theorem factor_bound (a : ℝ) (N k : ℕ) (hN : 0 < N) (hk : N ≤ k) :
    |a+(k:ℝ)| ≤ (1+|a|/(N:ℝ))*(k:ℝ) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hk' : (N:ℝ) ≤ k := by exact_mod_cast hk
  have h1 := abs_add_le a (k:ℝ)
  rw [abs_of_nonneg (show (0:ℝ) ≤ k from Nat.cast_nonneg k)] at h1
  have h2 := mul_le_mul_of_nonneg_left hk' (div_nonneg (abs_nonneg a) hN'.le)
  have he : |a|/(N:ℝ)*(N:ℝ) = |a| := div_mul_cancel₀ _ hN'.ne'
  rw [he] at h2
  linarith

theorem ratio_bound (a b c z : ℝ) (hc : 0 < c) (N : ℕ) (hN : 0 < N) :
    TailRatio (term a b c z) N (ratio a b z N) := by
  intro k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hN hk)
  have hden : 0 < (c+(k:ℝ))*((k:ℝ)+1) := by positivity
  have ha := factor_bound a N k hN hk
  have hb := factor_bound b N k hN hk
  have hmul := mul_le_mul ha hb (abs_nonneg _) (by positivity : 0 ≤ (1+|a|/(N:ℝ))*(k:ℝ))
  have hbase : (k:ℝ)*(k:ℝ) ≤ (c+(k:ℝ))*((k:ℝ)+1) := by nlinarith [mul_nonneg hc.le hk'.le]
  have hr : 0 ≤ ratio a b z N := ratio_nonneg _ _ _ _
  have hrat : |(a+(k:ℝ))*(b+(k:ℝ))*z/((c+(k:ℝ))*((k:ℝ)+1))| ≤ ratio a b z N := by
    rw [abs_div,abs_of_pos hden,abs_mul,abs_mul,div_le_iff₀ hden]
    calc
      _ ≤ ((1+|a|/(N:ℝ))*(k:ℝ))*((1+|b|/(N:ℝ))*(k:ℝ))*|z| := mul_le_mul_of_nonneg_right hmul (abs_nonneg z)
      _ = ratio a b z N*((k:ℝ)*(k:ℝ)) := by unfold ratio; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase hr
  simp only [term,Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ |term a b c z k| * ratio a b z N := mul_le_mul_of_nonneg_left hrat (abs_nonneg _)
    _ = _ := mul_comm _ _

theorem cast_ratio (a b z : ℚ) (N : ℕ) :
    ((ratio a b z N : ℚ) : ℝ) = ratio (a:ℝ) (b:ℝ) (z:ℝ) N := by
  simp [ratio]

/-- Output is a midpoint/radius pair in exact rationals. A failed tail guard
    rejects rather than relying on a truncated series outside its domain. -/
def certify (a b c z : ℚ) (N : ℕ) : Option (ℚ × ℚ) :=
  let r := ratio a b z N
  if 0 < c ∧ 0 < N ∧ r < 1 then
    some (∑ k ∈ Finset.range N, term a b c z k, |term a b c z N|/(1-r))
  else none

theorem certify_sound (a b c z : ℚ) (N : ℕ) (p e : ℚ)
    (h : certify a b c z N = some (p,e)) :
    0 < (c:ℝ) ∧ 0 ≤ (e:ℝ) ∧
      |ordinaryHypergeometric (𝔸 := ℝ) (a:ℝ) (b:ℝ) (c:ℝ) (z:ℝ)-p| ≤ e := by
  unfold certify at h
  dsimp only at h
  split at h
  next hh =>
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    have hc : (0:ℝ) < c := by exact_mod_cast hh.1
    have hr : ratio (a:ℝ) (b:ℝ) (z:ℝ) N < 1 := by rw [← cast_ratio]; exact_mod_cast hh.2.2
    refine ⟨hc,?_,?_⟩
    · have hpos : (0:ℚ) ≤ |term a b c z N|/(1-ratio a b z N) := div_nonneg (abs_nonneg _) (by linarith [hh.2.2])
      exact_mod_cast hpos
    rw [value_eq_series _ _ _ _ hc]
    push_cast
    simp_rw [cast_term,cast_ratio]
    exact ratio_tail_error _ _ _ (ratio_nonneg _ _ _ _) hr (ratio_bound _ _ _ _ hc _ hh.2.1)
  next _ => contradiction

end AxiomADResearch.HypergeometricSeriesCertificates
