import NativeRoundedBoundsProof
import RoundedEndpointValues
import Mathlib.Data.Rat.Cast.Lemmas

/-! Numerical interpretation of the native interval constructors and exact
    negation. The padding theorem is deliberately conditional on the two
    nearest-neighbour comparisons: subsequent arithmetic proofs must derive
    these comparisons from the locked native rounding kernels. -/
namespace AxiomADResearch.NativeRoundedNumericalBounds
open Aeneas Aeneas.Std Result native_guards RoundedWordOrder RoundedEndpointValues NativeRoundedBoundsProof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

noncomputable def realAtRank (r : Int) : ℝ := (valueAtRank r : ℝ)
noncomputable abbrev realValue (w : Word) : ℝ := realAtRank (rank w)
abbrev Bounded := rounded_ssa.BoundedWord

def encloses (b : Bounded) (x : ℝ) : Prop :=
  realValue b.lower.bv ≤ x ∧ x ≤ realValue b.upper.bv

theorem realAtRank_strictMono : StrictMono realAtRank := by
  intro a b hab
  unfold realAtRank
  exact_mod_cast valueAtRank_strictMono hab

theorem realAtRank_zero : realAtRank 0 = 0 := by
  simp [realAtRank,valueAtRank_zero]

theorem realAtRank_neg (r : Int) : realAtRank (-r) = -realAtRank r := by
  have h : valueAtRank (-r) = -valueAtRank r := by
    by_cases hr : 0 ≤ r
    · have he : (r.toNat : Int) = r := by omega
      rw [←he,valueAtRank_neg_nat,valueAtRank_nat]
    · have he : ((-r).toNat : Int) = -r := by omega
      calc
        valueAtRank (-r) = valueAtRank ((-r).toNat : Int) := by rw [he]
        _ = (units (-r).toNat : ℚ)/2^1074 := valueAtRank_nat _
        _ = -valueAtRank r := by
          have hh := valueAtRank_neg_nat (-r).toNat
          rw [he,neg_neg] at hh
          rw [hh,neg_neg]
  unfold realAtRank
  rw [h,Rat.cast_neg]

theorem nominal_enclosed (b : Bounded) (h : valid b) : encloses b (realValue b.estimate.bv) :=
  ⟨realAtRank_strictMono.monotone h.2.2.2.1,realAtRank_strictMono.monotone h.2.2.2.2⟩

/-- The padding inequalities need no uniform relative-error assumption.
    They also cover cancellation, zero, and subnormals. -/
theorem nearest_lower (x : ℝ) (r : Int)
    (h : |x-realAtRank r| ≤ |x-realAtRank (r-1)|) : realAtRank (r-1) ≤ x := by
  have hr : realAtRank (r-1) < realAtRank r := realAtRank_strictMono (by omega)
  by_contra! hbad
  rw [abs_of_nonpos (by linarith : x-realAtRank r≤0),
    abs_of_nonpos (by linarith : x-realAtRank (r-1)≤0)] at h
  linarith

theorem nearest_upper (x : ℝ) (r : Int)
    (h : |x-realAtRank r| ≤ |x-realAtRank (r+1)|) : x ≤ realAtRank (r+1) := by
  have hr : realAtRank r < realAtRank (r+1) := realAtRank_strictMono (by omega)
  by_contra! hbad
  rw [abs_of_nonneg (by linarith : 0≤x-realAtRank r),
    abs_of_nonneg (by linarith : 0≤x-realAtRank (r+1))] at h
  linarith

/-- Complete constructor policy and outward enclosure on successful return.
    The endpoint comparisons are explicit premises inside the postcondition,
    not assumptions that the Rust rounding algorithms satisfy them. -/
theorem bounds_numerical (estimate lo hi : U64) : rounded_ssa.BoundedWord.bounds estimate lo hi ⦃ r =>
    (r=none ↔ rejects estimate lo hi) ∧
    ∀ b, r=some b → b.estimate=estimate ∧ valid b ∧ encloses b (realValue estimate.bv) ∧
      ∀ l u x : ℝ, |l-realValue lo.bv| ≤ |l-realAtRank (rank lo.bv-1)| →
        |u-realValue hi.bv| ≤ |u-realAtRank (rank hi.bv+1)| →
        l ≤ x → x ≤ u → encloses b x ⦄ := by
  apply WP.spec_mono (bounds_complete estimate lo hi)
  intro r hr
  refine ⟨hr.1,?_⟩
  intro b hb
  obtain ⟨he,hv,hl,hu⟩ := hr.2 b hb
  refine ⟨he,hv,?_,?_⟩
  · rw [←he]; exact nominal_enclosed b hv
  · intro l u x hnl hnu hx hy
    exact ⟨(realAtRank_strictMono.monotone hl).trans ((nearest_lower l _ hnl).trans hx),
      hy.trans ((nearest_upper u _ hnu).trans (realAtRank_strictMono.monotone hu))⟩

theorem point_numerical (w : U64) : rounded_ssa.BoundedWord.point w ⦃ r =>
    (r=none ↔ ¬ finite w.bv) ∧ ∀ b, r=some b → valid b ∧
      b.estimate=w ∧ (∀ x : ℝ, encloses b x ↔ x=realValue w.bv) ⦄ := by
  apply WP.spec_mono (point_complete w)
  intro r hr
  refine ⟨hr.1,?_⟩
  intro b hb
  obtain ⟨he,hl,hu,hv⟩ := hr.2 b hb
  refine ⟨hv,he,?_⟩
  intro x
  unfold encloses
  rw [hl,hu]
  exact ⟨fun h=>le_antisymm h.2 h.1,fun h=>by rw [h]; exact ⟨le_rfl,le_rfl⟩⟩

theorem contains_zero_numerical (b : Bounded) : rounded_ssa.BoundedWord.contains_zero b ⦃ r =>
    r=true ↔ encloses b 0 ⦄ := by
  apply WP.spec_mono (contains_zero_complete b)
  intro r hr
  rw [hr]
  unfold containsRank encloses
  rw [←realAtRank_zero,realAtRank_strictMono.le_iff_le,realAtRank_strictMono.le_iff_le]

theorem positive_numerical (b : Bounded) : rounded_ssa.BoundedWord.positive b ⦃ r =>
    r=true ↔ 0 < realValue b.lower.bv ⦄ := by
  apply WP.spec_mono (positive_complete b)
  intro r hr
  rw [hr,←realAtRank_zero,realAtRank_strictMono.lt_iff_lt]

theorem neg_numerical (b : Bounded) : rounded_ssa.BoundedWord.neg b ⦃ r =>
    (valid r ↔ valid b) ∧ realValue r.estimate.bv = -realValue b.estimate.bv ∧
    realValue r.lower.bv = -realValue b.upper.bv ∧ realValue r.upper.bv = -realValue b.lower.bv ∧
    ∀ x : ℝ, encloses r (-x) ↔ encloses b x ⦄ := by
  apply WP.spec_mono (neg_complete b)
  intro r hr
  obtain ⟨he,hl,hu,hv⟩ := hr
  have he' : realValue r.estimate.bv = -realValue b.estimate.bv := by
    change realAtRank (rank r.estimate.bv) = _
    rw [he,realAtRank_neg]
  have hl' : realValue r.lower.bv = -realValue b.upper.bv := by
    change realAtRank (rank r.lower.bv) = _
    rw [hl,realAtRank_neg]
  have hu' : realValue r.upper.bv = -realValue b.lower.bv := by
    change realAtRank (rank r.upper.bv) = _
    rw [hu,realAtRank_neg]
  refine ⟨hv,he',hl',hu',?_⟩
  intro x
  unfold encloses
  rw [hl',hu',neg_le_neg_iff,neg_le_neg_iff]
  exact and_comm

/-- Express the old magnitude-lattice nearest-rounding guarantee in
    numerical units. Tie-breaking is unnecessary for enclosure soundness. -/
def nearestMagnitude (x : ℝ) (k : Nat) : Prop :=
  0 ≤ x ∧ k ≤ infinity ∧ ∀ j ≤ infinity, |x-(units k : ℝ)| ≤ |x-(units j : ℝ)|

noncomputable def scale : ℝ := 2^1074

theorem realAtRank_nat (k : Nat) : realAtRank (k : Int) = (units k : ℝ)/scale := by
  unfold realAtRank
  rw [valueAtRank_nat,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  rfl

private theorem scale_pos : 0 < scale := by unfold scale; positivity

attribute [irreducible] scale

/-- A nearest nonnegative magnitude also minimizes distance among signed
    ranks, not only among same-sign candidates. This includes both zeros. -/
theorem nearest_signed_positive (x : ℝ) (k : Nat) (h : nearestMagnitude x k) (j : Int)
    (hj : -(infinity : Int) ≤ j ∧ j ≤ (infinity : Int)) :
    |x/scale-realAtRank (k : Int)| ≤ |x/scale-realAtRank j| := by
  have hscale := scale_pos
  have ht : 0 ≤ x/scale := div_nonneg h.1 hscale.le
  have hp (n : Nat) (hn : n≤ infinity) :
      |x/scale-realAtRank (n : Int)| ≥ |x/scale-realAtRank (k : Int)| := by
    simp only [realAtRank_nat,←sub_div,abs_div,abs_of_pos hscale]
    exact div_le_div_of_nonneg_right (h.2.2 n hn) hscale.le
  by_cases hs : 0≤j
  · have he : (j.toNat : Int)=j := by omega
    have hb : j.toNat≤ infinity := by omega
    simpa only [he] using hp j.toNat hb
  · have he : ((-j).toNat : Int) = -j := by omega
    have hb : (-j).toNat≤ infinity := by omega
    have hp' := hp (-j).toNat hb
    rw [he,realAtRank_neg] at hp'
    have hv : realAtRank j ≤ 0 := by
      rw [←realAtRank_zero]
      exact realAtRank_strictMono.monotone (by omega)
    apply hp'.trans
    rw [abs_of_nonneg (by linarith : 0≤x/scale-realAtRank j)]
    apply abs_le.mpr
    constructor <;> linarith

theorem nearest_signed (x : ℝ) (k : Nat) (h : nearestMagnitude x k) (negative : Bool) (j : Int)
    (hj : -(infinity : Int) ≤ j ∧ j ≤ (infinity : Int)) :
    |(if negative then -(x/scale) else x/scale)-realAtRank (if negative then -(k : Int) else (k : Int))|
      ≤ |(if negative then -(x/scale) else x/scale)-realAtRank j| := by
  cases negative
  · exact nearest_signed_positive x k h j hj
  · have hh := nearest_signed_positive x k h (-j) (by omega)
    simp only [realAtRank_neg] at hh
    simp only [ite_true,realAtRank_neg]
    rw [show -(x/scale)- -realAtRank (k : Int) = -(x/scale-realAtRank (k : Int)) by ring,
      show -(x/scale)-realAtRank j = -(x/scale- -realAtRank j) by ring,abs_neg,abs_neg]
    exact hh

/-- Both padding comparisons follow from the independent magnitude-nearest
    contract when the selected word is finite and has the specified rank.
    The remaining native arithmetic bridge must establish that contract. -/
theorem nearest_word_neighbors (x : ℝ) (k : Nat) (h : nearestMagnitude x k)
    (negative : Bool) (w : Word) (hw : finite w)
    (hr : rank w = if negative then -(k : Int) else (k : Int)) :
    let t := if negative then -(x/scale) else x/scale
    |t-realValue w| ≤ |t-realAtRank (rank w-1)| ∧
      |t-realValue w| ≤ |t-realAtRank (rank w+1)| := by
  dsimp only
  have hb := finite_rank_bound w hw
  have hl := nearest_signed x k h negative (rank w-1) (by omega)
  have hu := nearest_signed x k h negative (rank w+1) (by omega)
  change |(if negative then -(x/scale) else x/scale)-realAtRank (rank w)| ≤ _ ∧
    |(if negative then -(x/scale) else x/scale)-realAtRank (rank w)| ≤ _
  rw [hr] at *
  exact ⟨hl,hu⟩

end AxiomADResearch.NativeRoundedNumericalBounds
