module
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

namespace AxiomADResearch.SeriesTailCertificates
open scoped BigOperators

/-- A tail ratio is a mathematical contract for the actual terms, not an
    estimate from a few observed ratios. -/
def TailRatio {E : Type*} [Norm E] (t : ℕ → E) (N : ℕ) (r : ℝ) : Prop :=
  ∀ k ≥ N, ‖t (k+1)‖ ≤ r * ‖t k‖

theorem ratio_majorant {E : Type*} [Norm E] (t : ℕ → E) (N : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (ht : TailRatio t N r) (k : ℕ) :
    ‖t (N+k)‖ ≤ ‖t N‖ * r^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show N+(k+1) = N+k+1 by omega, pow_succ]
    calc
      _ ≤ r * ‖t (N+k)‖ := ht _ (by omega)
      _ ≤ r * (‖t N‖ * r^k) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by ring

theorem ratio_tail_summable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (t : ℕ → E) (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (ht : TailRatio t N r) : Summable (fun k => t (N+k)) := by
  apply Summable.of_norm_bounded (g := fun k => ‖t N‖ * r^k)
  · exact (summable_geometric_of_lt_one hr hr1).mul_left _
  · exact ratio_majorant t N r hr ht

theorem ratio_summable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (t : ℕ → E) (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (ht : TailRatio t N r) : Summable t := by
  have h := ratio_tail_summable t N r hr hr1 ht
  exact (summable_nat_add_iff N).mp (by simpa [Nat.add_comm] using h)

theorem ratio_tail_error {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (t : ℕ → E) (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (ht : TailRatio t N r) : ‖(∑' k, t k) - ∑ k ∈ Finset.range N, t k‖ ≤ ‖t N‖ / (1-r) := by
  have hs := ratio_summable t N r hr hr1 ht
  have he := hs.sum_add_tsum_nat_add N
  rw [← he, add_sub_cancel_left]
  apply tsum_of_norm_bounded (g := fun k => ‖t N‖ * r^k)
  · rw [div_eq_mul_inv]
    exact ((summable_geometric_of_lt_one hr hr1).hasSum_iff.mpr (tsum_geometric_of_lt_one hr hr1)).mul_left _
  · intro k
    simpa [Nat.add_comm] using ratio_majorant t N r hr ht k

theorem ratio_later_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (t : ℕ → E) (N m : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (ht : TailRatio t N r) :
    ‖(∑' k, t k) - ∑ k ∈ Finset.range (N+m), t k‖ ≤ ‖t N‖ * r^m / (1-r) := by
  have h := ratio_tail_error t (N+m) r hr hr1 (fun k hk => ht k (by omega))
  exact h.trans (div_le_div_of_nonneg_right (ratio_majorant t N r hr ht m) (by linarith))

/-- Rational checker: the series-specific proof must establish TailRatio.
    An admitted result then supplies a certified absolute error bound. -/
def tailBudget (first : ℚ) (ratio tolerance : ℚ) : Bool :=
  decide (0 ≤ ratio ∧ ratio < 1 ∧ 0 ≤ tolerance ∧ |first| / (1-ratio) ≤ tolerance)

theorem tail_budget_sound (t : ℕ → ℝ) (N : ℕ) (first ratio tolerance : ℚ)
    (hf : t N = first) (ht : TailRatio t N ratio)
    (h : tailBudget first ratio tolerance = true) :
    |(∑' k, t k) - ∑ k ∈ Finset.range N, t k| ≤ tolerance := by
  change decide (_ ∧ _ ∧ _ ∧ _) = true at h
  have h : 0 ≤ ratio ∧ ratio < 1 ∧ 0 ≤ tolerance ∧ |first| / (1-ratio) ≤ tolerance := of_decide_eq_true h
  have hr : 0 ≤ (ratio:ℝ) := by exact_mod_cast h.1
  have hr1 : (ratio:ℝ) < 1 := by exact_mod_cast h.2.1
  have he := ratio_tail_error t N ratio hr hr1 ht
  rw [Real.norm_eq_abs, hf, Real.norm_eq_abs] at he
  exact he.trans (by exact_mod_cast h.2.2.2)

end AxiomADResearch.SeriesTailCertificates
