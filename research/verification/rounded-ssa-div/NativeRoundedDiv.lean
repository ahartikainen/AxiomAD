import RoundedDivExtraction
import NativeRoundedMul

/-! Native rounded division and reciprocal: signed numerical interpretation,
    exact zero guard, and the shared native four-corner interval hull. -/
namespace AxiomADResearch.NativeRoundedDiv
open Aeneas Aeneas.Std Result native_guards
open RoundedWordOrder NativeRoundedEndpointProof NativeRoundedNumericalBounds NativeRoundedAddSub NativeRoundedMul
open NativeBinary64Arithmetic NativeRoundedArithmeticProof
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- The native ratio is expressed in min-subnormal units. Its sign XOR and
    numerical rescaling reconstruct real division, including signed zero. -/
theorem signed_quotient_real (x y : BinaryParts) (hy0 : y.coefficient.val ≠ 0) :
    (if x.negative != y.negative then -(scaledMagnitude x*2^1074/scaledMagnitude y/scale)
      else scaledMagnitude x*2^1074/scaledMagnitude y/scale) =
      (scaledSigned x/scale)/(scaledSigned y/scale) := by
  rw [← show scale = (2 : ℝ)^1074 by unfold scale; rfl]
  have hs : scale ≠ 0 := by unfold scale; positivity
  have hy : scaledMagnitude y ≠ 0 := by
    unfold scaledMagnitude
    exact mul_ne_zero (by exact_mod_cast hy0) (by positivity)
  have h (v : BinaryParts) : scaledSigned v = if v.negative then -scaledMagnitude v else scaledMagnitude v := by
    unfold scaledSigned scaledMagnitude signedScaled signedCoeff
    cases v.negative <;> simp [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [h x,h y]
  cases hx : x.negative <;> cases hy' : y.negative <;> simp <;> field_simp

/-- Finite native division results satisfy both nearest-neighbour comparisons.
    The zero denominator branch cannot return a word. -/
theorem div_word_neighbors (a b w : U64) (h : divPost a.val b.val (some w))
    (hf : finite w.bv) : neighbors (realValue a.bv/realValue b.bv) w := by
  obtain ⟨x,hx,h⟩ := h
  cases x with
  | none => contradiction
  | some x =>
    obtain ⟨y,hy,h⟩ := h
    cases y with
    | none => contradiction
    | some y =>
      by_cases hz : y.coefficient.val = 0
      · simp [hz] at h
      · simp only [hz,ite_false] at h
        obtain ⟨k,hk,hw⟩ := h
        have hn := nearest_word_neighbors _ k (magnitude_nearest _ _ hk) (x.negative != y.negative) w.bv hf
          (packed_rank w k hk.2.1 _ hw)
        dsimp only at hn
        rw [signed_quotient_real x y hz,parts_real a x hx,parts_real b y hy] at hn
        exact hn

/-- The actual extracted endpoint applies the finite-word gate to division. -/
theorem div_endpoint (a b : U64) : rounded_ssa.endpoint a b true ⦃ r =>
    ∀ w, r=some w → finite w.bv ∧ neighbors (realValue a.bv/realValue b.bv) w ⦄ := by
  unfold rounded_ssa.endpoint
  simp only [ite_true]
  apply WP.spec_bind (rounded_div_words_spec a b)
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
      exact ⟨hf,div_word_neighbors a b v hr hf⟩
    · rw [ite_eq_right hf,hw] at ho
      contradiction

/-- A real denominator interval avoiding zero lies wholly on one side of zero. -/
theorem denominator_side (b : Bounded) (h : ¬ encloses b 0) :
    0 < realValue b.lower.bv ∨ realValue b.upper.bv < 0 := by
  unfold encloses at h
  by_cases hp : 0 < realValue b.lower.bv
  · exact Or.inl hp
  · exact Or.inr (lt_of_not_ge (fun hu => h ⟨le_of_not_gt hp,hu⟩))

/-- On either sign branch the reciprocal reverses endpoint order, and all
    enclosed denominators are nonzero. No sign premise about the numerator. -/
theorem reciprocal_bounds (b : Bounded) (y : ℝ) (hy : encloses b y)
    (hz : ¬ encloses b 0) : y ≠ 0 ∧
      1/realValue b.upper.bv ≤ 1/y ∧ 1/y ≤ 1/realValue b.lower.bv := by
  rcases denominator_side b hz with hp | hn
  · have hy' := lt_of_lt_of_le hp hy.1
    exact ⟨ne_of_gt hy',one_div_le_one_div_of_le hy' hy.2,one_div_le_one_div_of_le hp hy.1⟩
  · have hy' := lt_of_le_of_lt hy.2 hn
    exact ⟨ne_of_lt hy',one_div_le_one_div_of_neg_of_le hn hy.2,one_div_le_one_div_of_neg_of_le hy' hy.1⟩

/-- Four quotient corners cover every exact quotient when zero is excluded. -/
theorem quotient_corners (a b c : Bounded) (x y : ℝ) (hx : encloses a x) (hy : encloses b y)
    (hz : ¬ encloses b 0) (h : fourCorners a b c (· / ·)) : encloses c (x/y) := by
  obtain ⟨_,hl,hu⟩ := reciprocal_bounds b y hy hz
  obtain ⟨hll,hlh,hhl,hhh⟩ := h
  rw [div_eq_mul_one_div]
  apply scale_enclosed c _ _ x (1/y) hx
  · rw [mul_comm]
    apply scale_enclosed c _ _ (1/y) _ ⟨hl,hu⟩
    · rw [mul_comm,←div_eq_mul_one_div]; exact hlh
    · rw [mul_comm,←div_eq_mul_one_div]; exact hll
  · rw [mul_comm]
    apply scale_enclosed c _ _ (1/y) _ ⟨hl,hu⟩
    · rw [mul_comm,←div_eq_mul_one_div]; exact hhh
    · rw [mul_comm,←div_eq_mul_one_div]; exact hhl

/-- Native division rejects any interval containing zero, and on success
    returns a valid finite enclosure of all exact quotients. -/
theorem div_numerical (a b : Bounded) : rounded_ssa.BoundedWord.div a b ⦃ r =>
    (encloses b 0 → r=none) ∧
    ∀ c, r=some c → NativeRoundedBoundsProof.valid c ∧ ¬ encloses b 0 ∧
      (∀ x y : ℝ, encloses a x → encloses b y → y ≠ 0 ∧ encloses c (x/y)) ⦄ := by
  unfold rounded_ssa.BoundedWord.div
  apply WP.spec_bind (contains_zero_numerical b)
  intro z hz
  cases z with
  | false =>
    have hn : ¬ encloses b 0 := by intro h; have hf := hz.mpr h; contradiction
    apply WP.spec_mono (binary_hull_corners a b true (· / ·) div_endpoint)
    intro r hr
    refine ⟨fun h => (hn h).elim,?_⟩
    intro c hc
    obtain ⟨hv,h⟩ := hr c hc
    exact ⟨hv,hn,fun x y hx hy => ⟨(reciprocal_bounds b y hy hn).1,quotient_corners a b c x y hx hy hn h⟩⟩
  | true =>
    exact (WP.spec_ok _).mpr ⟨fun _ => rfl,by intro c hc; contradiction⟩

/-- The fixed native ONE word decodes to the real number one. -/
theorem one_value : realValue rounded_ssa.ONE.bv = 1 := by
  have hr : rank rounded_ssa.ONE.bv = (4607182418800017408 : Nat) := by
    rw [rounded_ssa.ONE]
    decide
  change realAtRank (rank rounded_ssa.ONE.bv) = 1
  rw [hr,realAtRank_nat]
  have h : RoundedEndpointValues.units 4607182418800017408 = 2^1074 := by decide
  rw [h,Nat.cast_pow,Nat.cast_ofNat]
  unfold scale
  exact div_self (by positivity)

/-- Native reciprocal uses `constant(ONE)` followed by `div`, not a
    separate floating-point implementation. Audit that exact composition. -/
theorem reciprocal_numerical (b : Bounded) : (do
    let one ← rounded_ssa.constant rounded_ssa.ONE
    rounded_ssa.BoundedWord.div one b) ⦃ r =>
    (encloses b 0 → r=none) ∧
    ∀ c, r=some c → NativeRoundedBoundsProof.valid c ∧ ¬ encloses b 0 ∧
      (∀ y : ℝ, encloses b y → y ≠ 0 ∧ encloses c (1/y)) ⦄ := by
  unfold rounded_ssa.constant
  apply WP.spec_bind (Pₘ := fun o => o = ({estimate := rounded_ssa.ONE, lower := rounded_ssa.ONE, upper := rounded_ssa.ONE} : Bounded)) ((WP.spec_ok _).mpr rfl)
  intro one hone
  subst one
  apply WP.spec_mono (div_numerical _ b)
  intro r hr
  refine ⟨hr.1,?_⟩
  intro c hc
  obtain ⟨hv,hz,h⟩ := hr.2 c hc
  refine ⟨hv,hz,fun y hy => h 1 y ?_ hy⟩
  unfold encloses
  simp only [one_value,le_refl,and_self]

end AxiomADResearch.NativeRoundedDiv
