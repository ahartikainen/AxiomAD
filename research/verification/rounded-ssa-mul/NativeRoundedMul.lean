import RoundedHullExtraction
import NativeRoundedAddSub

/-! Native rounded multiplication: exact numerical interpretation of the
    integer rounding kernel and reusable four-corner interval hull soundness. -/
namespace AxiomADResearch.NativeRoundedMul
open Aeneas Aeneas.Std Result native_guards
open RoundedWordOrder NativeRoundedEndpointProof NativeRoundedNumericalBounds NativeRoundedAddSub
open NativeBinary64Arithmetic NativeRoundedArithmeticProof
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- The XOR of the two signs reconstructs the exact real product, including
    either encoding of zero. The first division rescales the product to
    min-subnormal units; the second decodes those units to real values. -/
theorem signed_product_real (x y : BinaryParts) :
    (if x.negative != y.negative then -(scaledMagnitude x*scaledMagnitude y/2^1074/scale)
      else scaledMagnitude x*scaledMagnitude y/2^1074/scale) =
      (scaledSigned x/scale)*(scaledSigned y/scale) := by
  rw [← show scale = (2 : ℝ)^1074 by unfold scale; rfl]
  generalize scale = s
  unfold scaledSigned scaledMagnitude signedScaled signedCoeff
  cases hx : x.negative <;> cases hy : y.negative <;>
    simp [Int.cast_mul,Int.cast_pow,Int.cast_natCast] <;> ring

/-- A finite word returned by native multiplication satisfies both numerical
    neighbour comparisons. Overflow is not an admitted endpoint. -/
theorem mul_word_neighbors (a b w : U64) (h : mulPost a.val b.val (some w))
    (hf : finite w.bv) : neighbors (realValue a.bv*realValue b.bv) w := by
  obtain ⟨x,hx,h⟩ := h
  cases x with
  | none => contradiction
  | some x =>
    obtain ⟨y,hy,h⟩ := h
    cases y with
    | none => contradiction
    | some y =>
      obtain ⟨k,hk,hw⟩ := h
      have hn := nearest_word_neighbors _ k (magnitude_nearest _ _ hk) (x.negative != y.negative) w.bv hf
        (packed_rank w k hk.2.1 _ hw)
      dsimp only at hn
      rw [signed_product_real,parts_real a x hx,parts_real b y hy] at hn
      exact hn

/-- The actual extracted endpoint operation additionally checks finiteness. -/
theorem mul_endpoint (a b : U64) : rounded_ssa.endpoint a b false ⦃ r =>
    ∀ w, r=some w → finite w.bv ∧ neighbors (realValue a.bv*realValue b.bv) w ⦄ := by
  unfold rounded_ssa.endpoint
  simp only [Bool.false_eq_true,ite_false]
  apply WP.spec_bind (rounded_mul_words_spec a b)
  intro r hr
  cases r with
  | none => exact (WP.spec_ok _).mpr (by intro w hw; contradiction)
  | some v =>
    dsimp only
    apply WP.spec_mono (finite_spec v)
    intro o ho w hw
    by_cases hf : finite v.bv
    · rw [ite_eq_left hf] at ho
      rw [hw] at ho
      cases ho
      exact ⟨hf,mul_word_neighbors a b v hr hf⟩
    · rw [ite_eq_right hf,hw] at ho
      contradiction

/-- A corner need not be the selected min/max word. Its nearest-neighbour
    interval lies inside the padded hull by monotonicity of the decoded rank. -/
theorem padded_corner (c : Bounded) (lo hi w : U64) (t : ℝ)
    (hl : rank c.lower.bv ≤ rank lo.bv-1) (hu : rank hi.bv+1 ≤ rank c.upper.bv)
    (hlo : rank lo.bv ≤ rank w.bv) (hhi : rank w.bv ≤ rank hi.bv)
    (hn : neighbors t w) : encloses c t := by
  refine ⟨?_,?_⟩
  · exact (realAtRank_strictMono.monotone (show rank c.lower.bv ≤ rank w.bv-1 by omega)).trans
      (nearest_lower t _ hn.1)
  · exact (nearest_upper t _ hn.2).trans
      (realAtRank_strictMono.monotone (show rank w.bv+1 ≤ rank c.upper.bv by omega))

/-- Numerical corner coverage, independent of the particular endpoint
    operation (multiplication or division). -/
def fourCorners (a b c : Bounded) (f : ℝ → ℝ → ℝ) : Prop :=
    encloses c (f (realValue a.lower.bv) (realValue b.lower.bv)) ∧
    encloses c (f (realValue a.lower.bv) (realValue b.upper.bv)) ∧
    encloses c (f (realValue a.upper.bv) (realValue b.lower.bv)) ∧
    encloses c (f (realValue a.upper.bv) (realValue b.upper.bv))

/-- The two-level min/max tree and native padding enclose all four exact
    corner values, conditional only on the supplied endpoint contract. This
    is reusable for division without an assumption about rounding monotonicity. -/
theorem binary_hull_corners (a b : Bounded) (divide : Bool) (f : ℝ → ℝ → ℝ)
    (endpoint_spec : ∀ p q : U64, rounded_ssa.endpoint p q divide ⦃ r =>
      ∀ w, r=some w → finite w.bv ∧ neighbors (f (realValue p.bv) (realValue q.bv)) w ⦄) :
    rounded_ssa.BoundedWord.binary_hull a b divide ⦃ r =>
      ∀ c, r=some c → NativeRoundedBoundsProof.valid c ∧ fourCorners a b c f ⦄ := by
  unfold rounded_ssa.BoundedWord.binary_hull
  apply WP.spec_bind (endpoint_spec a.estimate b.estimate)
  intro re he
  cases re with
  | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
  | some e =>
    dsimp only
    apply WP.spec_bind (endpoint_spec a.lower b.lower)
    intro rll hll
    cases rll with
    | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
    | some ll =>
      dsimp only
      apply WP.spec_bind (endpoint_spec a.lower b.upper)
      intro rlh hlh
      cases rlh with
      | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
      | some lh =>
        dsimp only
        apply WP.spec_bind (endpoint_spec a.upper b.lower)
        intro rhl hhl
        cases rhl with
        | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
        | some hl =>
          dsimp only
          apply WP.spec_bind (endpoint_spec a.upper b.upper)
          intro rhh hhh
          cases rhh with
          | none => exact (WP.spec_ok _).mpr (by intro c hc; contradiction)
          | some hh =>
            dsimp only
            apply WP.spec_bind (min_spec ll lh)
            intro ml hml
            apply WP.spec_bind (min_spec hl hh)
            intro mr hmr
            apply WP.spec_bind (min_spec ml mr)
            intro lo hlo
            apply WP.spec_bind (max_spec ll lh)
            intro ul hul
            apply WP.spec_bind (max_spec hl hh)
            intro ur hur
            apply WP.spec_bind (max_spec ul ur)
            intro hi hhi
            have hml' := min_rank ll.bv lh.bv
            have hmr' := min_rank hl.bv hh.bv
            have hlo' := min_rank ml.bv mr.bv
            have hul' := max_rank ll.bv lh.bv
            have hur' := max_rank hl.bv hh.bv
            have hhi' := max_rank ul.bv ur.bv
            rw [←hml] at hml'
            rw [←hmr] at hmr'
            rw [←hlo] at hlo'
            rw [←hul] at hul'
            rw [←hur] at hur'
            rw [←hhi] at hhi'
            apply WP.spec_mono (NativeRoundedBoundsProof.bounds_complete e lo hi)
            intro r hr c hc
            obtain ⟨_,hv,cl,cu⟩ := hr.2 c hc
            refine ⟨hv,?_⟩
            exact ⟨padded_corner c lo hi ll _ cl cu (hlo'.1.trans hml'.1) (hul'.1.trans hhi'.1) (hll ll rfl).2,
              padded_corner c lo hi lh _ cl cu (hlo'.1.trans hml'.2) (hul'.2.trans hhi'.1) (hlh lh rfl).2,
              padded_corner c lo hi hl _ cl cu (hlo'.2.trans hmr'.1) (hur'.1.trans hhi'.2) (hhl hl rfl).2,
              padded_corner c lo hi hh _ cl cu (hlo'.2.trans hmr'.2) (hur'.2.trans hhi'.2) (hhh hh rfl).2⟩

/-- For either sign of a multiplier, coverage of the two scaled endpoints
    implies coverage of every scaled interior point. -/
theorem scale_enclosed (c : Bounded) (a b x k : ℝ) (hx : a≤x ∧ x≤b)
    (ha : encloses c (a*k)) (hb : encloses c (b*k)) : encloses c (x*k) := by
  by_cases hk : 0≤k
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 hk),
      (mul_le_mul_of_nonneg_right hx.2 hk).trans hb.2⟩
  · have hk' : k≤0 := le_of_lt (lt_of_not_ge hk)
    exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 hk'),
      (mul_le_mul_of_nonpos_right hx.1 hk').trans ha.2⟩

/-- The four-corner hull is sufficient even for mixed-sign intervals and
    degenerate intervals. No positivity assumptions are needed. -/
theorem product_corners (a b c : Bounded) (x y : ℝ) (hx : encloses a x) (hy : encloses b y)
    (h : fourCorners a b c (· * ·)) : encloses c (x*y) := by
  obtain ⟨hll,hlh,hhl,hhh⟩ := h
  apply scale_enclosed c _ _ x y hx
  · rw [mul_comm]
    exact scale_enclosed c _ _ y _ hy (by simpa only [mul_comm] using hll) (by simpa only [mul_comm] using hlh)
  · rw [mul_comm]
    exact scale_enclosed c _ _ y _ hy (by simpa only [mul_comm] using hhl) (by simpa only [mul_comm] using hhh)

/-- Successful native interval multiplication is valid and encloses the
    product of every pair of real operands in the original intervals. -/
theorem mul_numerical (a b : Bounded) : rounded_ssa.BoundedWord.mul a b ⦃ r =>
    ∀ c, r=some c → NativeRoundedBoundsProof.valid c ∧
      (∀ x y : ℝ, encloses a x → encloses b y → encloses c (x*y)) ⦄ := by
  unfold rounded_ssa.BoundedWord.mul
  apply WP.spec_mono (binary_hull_corners a b false (· * ·) mul_endpoint)
  intro r hr c hc
  obtain ⟨hv,h⟩ := hr c hc
  exact ⟨hv,fun x y hx hy => product_corners a b c x y hx hy h⟩

end AxiomADResearch.NativeRoundedMul
