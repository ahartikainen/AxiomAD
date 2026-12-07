module
public import SeriesTailCertificates
public import Mathlib.Analysis.SpecialFunctions.Bessel

@[expose] public section

namespace AxiomADResearch.BesselSeriesCertificates
open SeriesTailCertificates
open scoped BigOperators

/-- sign = -1 is the Bessel J series; sign = +1 is modified Bessel I.
    Integer orders n≥0 suffice for Stan's integer-order Bessel API. -/
def term {K : Type*} [Field K] (sign : K) (n : ℕ) (x : K) : ℕ → K
  | 0 => (x/2)^n/(n.factorial:K)
  | k+1 => term sign n x k * (sign*(x/2)^2/(((k:K)+1)*((n:K)+k+1)))

theorem cast_term (sign x : ℚ) (n k : ℕ) :
    ((term sign n x k : ℚ):ℝ) = term (sign:ℝ) n (x:ℝ) k := by
  induction k with
  | zero => simp [term]
  | succ k ih => simp [term,ih]

theorem term_closed {K : Type*} [Field K] [CharZero K] (sign x : K) (n k : ℕ) :
    term sign n x k = (x/2)^n * (sign*(x/2)^2)^k /
      ((k.factorial:K)*((n+k).factorial:K)) := by
  induction k with
  | zero => simp [term]
  | succ k ih =>
    rw [term,ih,Nat.factorial_succ,show n+(k+1) = (n+k)+1 by omega,Nat.factorial_succ]
    push_cast
    simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
    ring

noncomputable def value (sign : ℝ) (n : ℕ) (x : ℝ) : ℝ := ∑' k, term sign n x k

def ratio {K : Type*} [Field K] [LinearOrder K] (sign : K) (n : ℕ) (x : K) (N : ℕ) : K :=
  |sign| * (x/2)^2 / (((N:K)+1)*((n:K)+N+1))

theorem ratio_nonneg (sign : ℝ) (n : ℕ) (x : ℝ) (N : ℕ) : 0 ≤ ratio sign n x N := by
  unfold ratio
  positivity

theorem ratio_bound (sign : ℝ) (n : ℕ) (x : ℝ) (N : ℕ) :
    TailRatio (term sign n x) N (ratio sign n x N) := by
  intro k hk
  have hNk : (N:ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0:ℝ) < ((N:ℝ)+1)*((n:ℝ)+N+1) := by positivity
  have hd' : (0:ℝ) < ((k:ℝ)+1)*((n:ℝ)+k+1) := by positivity
  have hle : ((N:ℝ)+1)*((n:ℝ)+N+1) ≤ ((k:ℝ)+1)*((n:ℝ)+k+1) := by gcongr
  have he : |sign*(x/2)^2/(((k:ℝ)+1)*((n:ℝ)+k+1))| ≤ ratio sign n x N := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (x/2)),abs_of_pos hd']
    unfold ratio
    exact div_le_div_of_nonneg_left (by positivity) hd hle
  simp only [term,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (mul_comm _ _)

theorem ratio_eventual (sign : ℝ) (n : ℕ) (x : ℝ) : ∃ N : ℕ, ratio sign n x N < 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|sign| * (x/2)^2)
  use N
  unfold ratio
  rw [div_lt_iff₀ (by positivity),one_mul]
  have h : (N:ℝ) ≤ ((N:ℝ)+1)*((n:ℝ)+N+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) n,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) n)]
  exact hN.trans_le h

theorem summable_terms (sign : ℝ) (n : ℕ) (x : ℝ) : Summable (term sign n x) := by
  obtain ⟨N,hN⟩ := ratio_eventual sign n x
  exact ratio_summable _ _ _ (ratio_nonneg _ _ _ _) hN (ratio_bound _ _ _ _)

theorem cast_ratio (sign x : ℚ) (n N : ℕ) :
    ((ratio sign n x N : ℚ):ℝ) = ratio (sign:ℝ) n (x:ℝ) N := by simp [ratio]

def certify (sign : ℚ) (n : ℕ) (x : ℚ) (N : ℕ) : Option (ℚ × ℚ) :=
  let r := ratio sign n x N
  if r < 1 then some (∑ k ∈ Finset.range N, term sign n x k, |term sign n x N|/(1-r)) else none

theorem certify_sound (sign x : ℚ) (n N : ℕ) (p e : ℚ)
    (h : certify sign n x N = some (p,e)) :
    |value sign n x-p| ≤ e := by
  unfold certify at h
  dsimp only at h
  split at h
  next hr =>
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    have hr' : ratio (sign:ℝ) n (x:ℝ) N < 1 := by rw [← cast_ratio]; exact_mod_cast hr
    unfold value
    push_cast
    simp_rw [cast_term,cast_ratio]
    exact ratio_tail_error _ _ _ (ratio_nonneg _ _ _ _) hr' (ratio_bound _ _ _ _)
  next _ => contradiction

/-- Bridge to Mathlib's independently defined complex Bessel J; not merely a
    certificate of an invented recurrence. Modified Bessel I uses the same
    regularized hypergeometric coefficients with positive argument. -/
theorem value_regularized (sign x : ℝ) (n : ℕ) :
    (↑(value sign n x):ℂ) = ((x:ℂ)/2)^n *
      Complex.regularizedHGFun 0 {(n:ℂ)+1} ((sign:ℂ)*((x:ℂ)/2)^2) := by
  unfold value Complex.regularizedHGFun Complex.regularizedHGFunSeries
  rw [Complex.ofReal_tsum, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [term_closed]
  push_cast
  simp only [Complex.regularizedHGFunCoeff,Multiset.map_zero,Multiset.prod_zero,
    Multiset.map_singleton,Multiset.prod_singleton,one_div,smul_eq_mul]
  rw [show (n:ℂ)+1+(k:ℂ) = ((n+k:ℕ):ℂ)+1 by push_cast; ring,Complex.Gamma_nat_eq_factorial]
  ring

theorem value_besselJ (n : ℕ) (x : ℝ) :
    (↑(value (-1) n x):ℂ) = Complex.besselJ (n:ℂ) (x:ℂ) := by
  rw [value_regularized,Complex.besselJ_def]
  simp [Complex.cpow_natCast]

theorem certify_besselJ (n N : ℕ) (x p e : ℚ) (h : certify (-1) n x N = some (p,e)) :
    |(Complex.besselJ (n:ℂ) (x:ℂ)).re-p| ≤ e := by
  have hv := congrArg Complex.re (value_besselJ n (x:ℝ))
  simp only [Complex.ofReal_re] at hv
  rw [← show value (-1) n (x:ℝ) = (Complex.besselJ (n:ℂ) (x:ℂ)).re by exact_mod_cast hv]
  simpa only [Rat.cast_neg,Rat.cast_one] using certify_sound (-1) x n N p e h

end AxiomADResearch.BesselSeriesCertificates
