import NativeWideRoundedProof
import NativeRoundedNumericalBounds

/-! Numerical bridge from the locked native wide rounding kernels to the
    finite endpoint rank, followed by the actual interval add/sub operations.
    No uniform relative-error hypothesis is required. -/
namespace AxiomADResearch.NativeRoundedAddSub
open Aeneas Aeneas.Std Result native_guards
open RoundedWordOrder RoundedEndpointValues NativeRoundedBoundsProof NativeRoundedNumericalBounds
open NativeBinary64Cells NativeBinary64Arithmetic NativeBinary64Rounding NativeRoundedArithmeticProof NativeWideRoundedProof
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- The arithmetic kernel and the independently decoded endpoints have the
    same magnitude lattice, including the virtual overflow neighbour. -/
theorem lattice_eq (k : Nat) : indexMagnitude k = units k := rfl

/-- Exact correspondence between the native binary decomposition and the
    independent finite endpoint interpretation. -/
theorem parts_real (w : U64) (v : BinaryParts) (h : partsPost w.val (some v)) :
    scaledSigned v / scale = realValue w.bv := by
  obtain ⟨_,hn,hc,hp⟩ := h
  have he : w.val / NativeBinary64Cells.fractionUnit % 2048 =
      RoundedWordOrder.magnitudeIndex w.bv / RoundedEndpointValues.fractionUnit := by
    change w.val / 4503599627370496 % 2048 = (w.val % 9223372036854775808) / 4503599627370496
    omega
  have hf : w.val % NativeBinary64Cells.fractionUnit =
      RoundedWordOrder.magnitudeIndex w.bv % RoundedEndpointValues.fractionUnit := by
    change w.val % 4503599627370496 = w.val % 9223372036854775808 % 4503599627370496
    omega
  have hm : v.coefficient.val * 2^v.power.val = units (RoundedWordOrder.magnitudeIndex w.bv) := by
    rw [hc,hp,he,hf]
    rfl
  have hh : v.negative = decide (RoundedWordOrder.sign ≤ w.val) := hn
  unfold scaledSigned signedScaled signedCoeff
  rw [hm,hh]
  change _ = realAtRank (rank w.bv)
  rw [rank_magnitude]
  change _ = realAtRank (if w.val < RoundedWordOrder.sign then
    (RoundedWordOrder.magnitudeIndex w.bv : Int) else -(RoundedWordOrder.magnitudeIndex w.bv : Int))
  by_cases hs : w.val < RoundedWordOrder.sign
  · have hns : ¬ RoundedWordOrder.sign ≤ w.val := by omega
    simp [hs,hns,realAtRank_nat]
  · have hns : RoundedWordOrder.sign ≤ w.val := by omega
    simp [hs,hns,realAtRank_neg,realAtRank_nat,neg_div]

/-- The word produced by the signed packing rule has the exact signed rank. -/
theorem packed_rank (w : U64) (k : Nat) (hk : k ≤ infinityIndex) (negative : Bool)
    (h : w.val = if negative then NativeNegateWord.flipped k else k) :
    rank w.bv = if negative then -(k : Int) else (k : Int) := by
  change rankNat w.val = _
  rw [h]
  unfold infinityIndex at hk
  cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · unfold rankNat RoundedWordOrder.sign
    rw [ite_eq_left (by omega)]
  · unfold NativeNegateWord.flipped NativeNegateWord.sign rankNat RoundedWordOrder.sign
    rw [ite_eq_left (by omega : k < 9223372036854775808)]
    rw [ite_eq_right (by omega : ¬ k + 9223372036854775808 < 9223372036854775808)]
    omega

/-- Dropping tie-breaking does not weaken the enclosure argument. -/
theorem magnitude_nearest (x : ℝ) (k : Nat) (h : nearestExtended x k) : nearestMagnitude x k := by
  refine ⟨h.1,h.2.1,?_⟩
  intro j hj
  simpa only [lattice_eq] using (h.2.2 j hj).1

/-- The sign chosen by the wide-add kernel reconstructs the exact signed
    sum, including exact cancellation and both encodings of zero. -/
theorem signed_sum_real (x y : BinaryParts) :
    (if sumNegative x y then -(|scaledSigned x+scaledSigned y|/scale)
      else |scaledSigned x+scaledSigned y|/scale) = scaledSigned x/scale + scaledSigned y/scale := by
  rw [←sumMag_abs]
  have hs : ((signedCoeff (sumNegative x y) (sumMag x y) : Int) : ℝ) = scaledSigned x+scaledSigned y := by
    rw [sumMag_signed]
    simp [scaledSigned]
  cases h : sumNegative x y <;>
    simp only [h, signedCoeff, Bool.false_eq_true, ite_false, ite_true, Int.cast_neg, Int.cast_natCast] at hs ⊢ <;>
    rw [←add_div,←hs] <;> ring

/-- The native word rounding result, if finite, is close enough for one-step
    outward padding on both sides. Overflow is deliberately not interpreted
    as a finite real number. -/
def neighbors (target : ℝ) (w : U64) : Prop :=
    |target-realValue w.bv| ≤ |target-realAtRank (rank w.bv-1)| ∧
    |target-realValue w.bv| ≤ |target-realAtRank (rank w.bv+1)|

theorem wide_add_neighbors (a b : U64) (w : U64) (h : wideAddPost a.val b.val (some w))
    (hf : finite w.bv) : neighbors (realValue a.bv+realValue b.bv) w := by
  obtain ⟨x,hx,h⟩ := h
  cases x with
  | none => contradiction
  | some x =>
    obtain ⟨y,hy,h⟩ := h
    cases y with
    | none => contradiction
    | some y =>
      obtain ⟨k,hk,hw⟩ := h
      have hn := nearest_word_neighbors _ k (magnitude_nearest _ _ hk) (sumNegative x y) w.bv hf
        (packed_rank w k hk.2.1 _ hw)
      dsimp only at hn
      rw [signed_sum_real,parts_real a x hx,parts_real b y hy] at hn
      exact hn

/-- Expose the endpoint guarantee directly on the extracted native call. -/
theorem add_endpoint (a b : U64) : wide_rounded_arithmetic.wide_add_words a b ⦃ r =>
    ∀ w, r=some w → finite w.bv → neighbors (realValue a.bv+realValue b.bv) w ⦄ := by
  apply WP.spec_mono (wide_add_total a b)
  intro r hr w hw hf
  rw [hw] at hr
  exact wide_add_neighbors a b w hr.1 hf

theorem sub_endpoint (a b : U64) : wide_rounded_arithmetic.wide_sub_words a b ⦃ r =>
    ∀ w, r=some w → finite w.bv → neighbors (realValue a.bv-realValue b.bv) w ⦄ := by
  unfold wide_rounded_arithmetic.wide_sub_words
  apply WP.spec_bind (NativeRoundedBoundsProof.negate_word_spec b)
  intro q hq
  apply WP.spec_mono (add_endpoint a q)
  intro r hr w hw hf
  have he : realValue q.bv = -realValue b.bv := by
    change realAtRank (rank q.bv) = _
    rw [flip_rank_neg b q hq,realAtRank_neg]
  rw [sub_eq_add_neg,←he]
  exact hr w hw hf

/-- On success, both unpadded words used for the outer endpoints are finite. -/
theorem bounds_input_finite (estimate lo hi : U64) (r : Option NativeRoundedBoundsProof.Bounded)
    (h : r=none ↔ rejects estimate lo hi) (c : NativeRoundedBoundsProof.Bounded) (hc : r=some c) :
    finite lo.bv ∧ finite hi.bv := by
  constructor
  · by_contra hn
    have hb := h.mpr (Or.inr (Or.inl (Or.inl hn)))
    rw [hc] at hb
    contradiction
  · by_contra hn
    have hb := h.mpr (Or.inr (Or.inr (Or.inl hn)))
    rw [hc] at hb
    contradiction

/-- A successful interval addition encloses the exact sum of *all* real
    operands in the two input intervals, not merely their estimates. -/
theorem add_numerical (a b : NativeRoundedBoundsProof.Bounded) : rounded_ssa.BoundedWord.add a b ⦃ r =>
    ∀ c, r=some c → valid c ∧
      (∀ x y : ℝ, encloses a x → encloses b y → encloses c (x+y)) ⦄ := by
  unfold rounded_ssa.BoundedWord.add
  apply WP.spec_bind (add_endpoint a.estimate b.estimate)
  intro re he
  cases re with
  | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
  | some e =>
    dsimp only
    apply WP.spec_bind (add_endpoint a.lower b.lower)
    intro rl hl
    cases rl with
    | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
    | some l =>
      dsimp only
      apply WP.spec_bind (add_endpoint a.upper b.upper)
      intro ru hu
      cases ru with
      | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
      | some u =>
        dsimp only
        apply WP.spec_mono (bounds_numerical e l u)
        intro r hr c hc
        obtain ⟨hfl,hfu⟩ := bounds_input_finite e l u r hr.1 c hc
        obtain ⟨_,hv,_,hb⟩ := hr.2 c hc
        refine ⟨hv,?_⟩
        intro x y hx hy
        exact hb _ _ _ (hl l rfl hfl).1 (hu u rfl hfu).2 (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

/-- Subtraction must use the crossed endpoints of the second interval. -/
theorem sub_numerical (a b : NativeRoundedBoundsProof.Bounded) : rounded_ssa.BoundedWord.sub a b ⦃ r =>
    ∀ c, r=some c → valid c ∧
      (∀ x y : ℝ, encloses a x → encloses b y → encloses c (x-y)) ⦄ := by
  unfold rounded_ssa.BoundedWord.sub
  apply WP.spec_bind (sub_endpoint a.estimate b.estimate)
  intro re he
  cases re with
  | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
  | some e =>
    dsimp only
    apply WP.spec_bind (sub_endpoint a.lower b.upper)
    intro rl hl
    cases rl with
    | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
    | some l =>
      dsimp only
      apply WP.spec_bind (sub_endpoint a.upper b.lower)
      intro ru hu
      cases ru with
      | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
      | some u =>
        dsimp only
        apply WP.spec_mono (bounds_numerical e l u)
        intro r hr c hc
        obtain ⟨hfl,hfu⟩ := bounds_input_finite e l u r hr.1 c hc
        obtain ⟨_,hv,_,hb⟩ := hr.2 c hc
        refine ⟨hv,?_⟩
        intro x y hx hy
        exact hb _ _ _ (hl l rfl hfl).1 (hu u rfl hfu).2 (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

end AxiomADResearch.NativeRoundedAddSub
