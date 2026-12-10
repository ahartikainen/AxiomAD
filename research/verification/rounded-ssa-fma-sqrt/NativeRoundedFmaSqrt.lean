import RoundedFmaSqrtExtraction
import NativeRoundedDiv

/-! Native fused multiply-add and strictly-positive square root. The fused
    endpoint is the exact real product plus addend with one rounding. -/
namespace AxiomADResearch.NativeRoundedFmaSqrt
open Aeneas Aeneas.Std Result native_guards
open RoundedWordOrder NativeRoundedEndpointProof NativeRoundedNumericalBounds NativeRoundedAddSub NativeRoundedMul
open NativeBinary64Arithmetic NativeRoundedArithmeticProof NativeWideRoundedProof
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- The sum sign reconstructs the exact fused target after both scalings. -/
theorem signed_fma_real (x y z prod addend : BinaryParts)
    (hpn : prod.negative = (x.negative != y.negative))
    (hpc : prod.coefficient.val = x.coefficient.val*y.coefficient.val)
    (hpp : prod.power.val = x.power.val+y.power.val)
    (han : addend.negative = z.negative) (hac : addend.coefficient = z.coefficient)
    (hap : addend.power.val = z.power.val+1074) :
    (if sumNegative prod addend then -(|scaledSigned x*scaledSigned y/2^1074 + scaledSigned z|/scale)
      else |scaledSigned x*scaledSigned y/2^1074 + scaledSigned z|/scale) =
      (scaledSigned x/scale)*(scaledSigned y/scale)+scaledSigned z/scale := by
  have he := fma_exact_target x y z prod addend hpn hpc hpp han hac hap
  have hs := signed_sum_real prod addend
  have hp : (0:ℝ) ≤ 2^1074 := by positivity
  rw [←he,abs_div,abs_of_nonneg hp]
  rw [← show scale = (2:ℝ)^1074 by unfold scale; rfl] at he ⊢
  generalize scale = s at he hs ⊢
  have ht : (scaledSigned prod / s + scaledSigned addend / s) / s =
      (scaledSigned x / s) * (scaledSigned y / s) + scaledSigned z / s := by
    rw [←add_div, he]
    ring
  cases h : sumNegative prod addend <;>
    simp only [h, Bool.false_eq_true, ite_false, ite_true] at hs ⊢ <;>
    rw [←ht,←hs] <;> ring

/-- A finite native fused result obeys both nearest-neighbour comparisons. -/
theorem fma_word_neighbors (a b c w : U64) (h : wideFmaPost a.val b.val c.val (some w))
    (hf : finite w.bv) : neighbors (realValue a.bv*realValue b.bv+realValue c.bv) w := by
  obtain ⟨x,hx,h⟩ := h
  cases x with
  | none => contradiction
  | some x =>
    obtain ⟨y,hy,h⟩ := h
    cases y with
    | none => contradiction
    | some y =>
      obtain ⟨z,hz,h⟩ := h
      cases z with
      | none => contradiction
      | some z =>
        obtain ⟨prod,addend,hpn,hpc,hpp,han,hac,hap,k,hk,hw⟩ := h
        have hn := nearest_word_neighbors _ k (magnitude_nearest _ _ hk) (sumNegative prod addend) w.bv hf
          (packed_rank w k hk.2.1 _ hw)
        dsimp only at hn
        rw [signed_fma_real x y z prod addend hpn hpc hpp han hac hap,
          parts_real a x hx,parts_real b y hy,parts_real c z hz] at hn
        exact hn

/-- The extracted FMA endpoint applies the native finite-word gate. -/
theorem fma_endpoint (a b c : U64) : rounded_ssa.fma_endpoint a b c ⦃ r =>
    ∀ w, r=some w → finite w.bv ∧ neighbors (realValue a.bv*realValue b.bv+realValue c.bv) w ⦄ := by
  unfold rounded_ssa.fma_endpoint
  apply WP.spec_bind (wide_fma_words_spec a b c)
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
      exact ⟨hf,fma_word_neighbors a b c v hr hf⟩
    · rw [ite_eq_right hf,hw] at ho
      contradiction

/-- The eight exact fused corner values are contained in the result. -/
def eightCorners (a b c d : Bounded) : Prop :=
    encloses d (realValue a.lower.bv*realValue b.lower.bv+realValue c.lower.bv) ∧
    encloses d (realValue a.lower.bv*realValue b.lower.bv+realValue c.upper.bv) ∧
    encloses d (realValue a.lower.bv*realValue b.upper.bv+realValue c.lower.bv) ∧
    encloses d (realValue a.lower.bv*realValue b.upper.bv+realValue c.upper.bv) ∧
    encloses d (realValue a.upper.bv*realValue b.lower.bv+realValue c.lower.bv) ∧
    encloses d (realValue a.upper.bv*realValue b.lower.bv+realValue c.upper.bv) ∧
    encloses d (realValue a.upper.bv*realValue b.upper.bv+realValue c.lower.bv) ∧
    encloses d (realValue a.upper.bv*realValue b.upper.bv+realValue c.upper.bv)

/-- Actual nine endpoint calls, balanced min/max trees, and final padding. -/
theorem fma_hull_corners (a b c : Bounded) : rounded_ssa.BoundedWord.fma a b c ⦃ r =>
    ∀ d, r=some d → NativeRoundedBoundsProof.valid d ∧ eightCorners a b c d ⦄ := by
  unfold rounded_ssa.BoundedWord.fma
  apply WP.spec_bind (fma_endpoint a.estimate b.estimate c.estimate)
  intro r0 h0
  cases r0 with
  | none => exact (WP.spec_ok _).mpr (by intro d hd; contradiction)
  | some w0 =>
    dsimp only
    apply WP.spec_bind (fma_endpoint a.lower b.lower c.lower)
    intro r1 h1
    cases r1 with
    | none => exact (WP.spec_ok _).mpr (by intro d hd; contradiction)
    | some w1 =>
      dsimp only
      apply WP.spec_bind (fma_endpoint a.lower b.lower c.upper)
      intro r2 h2
      cases r2 with
      | none => exact (WP.spec_ok _).mpr (by intro d hd; contradiction)
      | some w2 =>
        dsimp only
        apply WP.spec_bind (fma_endpoint a.lower b.upper c.lower)
        intro r3 h3
        cases r3 with
        | none => exact (WP.spec_ok _).mpr (by intro d hd; contradiction)
        | some w3 =>
          dsimp only
          apply WP.spec_bind (fma_endpoint a.lower b.upper c.upper)
          intro r4 h4
          cases r4 with
          | none => exact (WP.spec_ok _).mpr (by intro d hd; contradiction)
          | some w4 =>
            dsimp only
            apply WP.spec_bind (fma_endpoint a.upper b.lower c.lower)
            intro r5 h5
            cases r5 with
            | none => exact (WP.spec_ok _).mpr (by intro d hd; contradiction)
            | some w5 =>
              dsimp only
              apply WP.spec_bind (fma_endpoint a.upper b.lower c.upper)
              intro r6 h6
              cases r6 with
              | none => exact (WP.spec_ok _).mpr (by intro d hd; contradiction)
              | some w6 =>
                dsimp only
                apply WP.spec_bind (fma_endpoint a.upper b.upper c.lower)
                intro r7 h7
                cases r7 with
                | none => exact (WP.spec_ok _).mpr (by intro d hd; contradiction)
                | some w7 =>
                  dsimp only
                  apply WP.spec_bind (fma_endpoint a.upper b.upper c.upper)
                  intro r8 h8
                  cases r8 with
                  | none => exact (WP.spec_ok _).mpr (by intro d hd; contradiction)
                  | some w8 =>
                    dsimp only
                    apply WP.spec_bind (min_spec w1 w2)
                    intro l1 hl1
                    have hl1' := min_rank w1.bv w2.bv
                    rw [←hl1] at hl1'
                    apply WP.spec_bind (min_spec w3 w4)
                    intro l2 hl2
                    have hl2' := min_rank w3.bv w4.bv
                    rw [←hl2] at hl2'
                    apply WP.spec_bind (min_spec l1 l2)
                    intro l3 hl3
                    have hl3' := min_rank l1.bv l2.bv
                    rw [←hl3] at hl3'
                    apply WP.spec_bind (min_spec w5 w6)
                    intro l4 hl4
                    have hl4' := min_rank w5.bv w6.bv
                    rw [←hl4] at hl4'
                    apply WP.spec_bind (min_spec w7 w8)
                    intro l5 hl5
                    have hl5' := min_rank w7.bv w8.bv
                    rw [←hl5] at hl5'
                    apply WP.spec_bind (min_spec l4 l5)
                    intro l6 hl6
                    have hl6' := min_rank l4.bv l5.bv
                    rw [←hl6] at hl6'
                    apply WP.spec_bind (min_spec l3 l6)
                    intro l7 hl7
                    have hl7' := min_rank l3.bv l6.bv
                    rw [←hl7] at hl7'
                    apply WP.spec_bind (max_spec w1 w2)
                    intro u1 hu1
                    have hu1' := max_rank w1.bv w2.bv
                    rw [←hu1] at hu1'
                    apply WP.spec_bind (max_spec w3 w4)
                    intro u2 hu2
                    have hu2' := max_rank w3.bv w4.bv
                    rw [←hu2] at hu2'
                    apply WP.spec_bind (max_spec u1 u2)
                    intro u3 hu3
                    have hu3' := max_rank u1.bv u2.bv
                    rw [←hu3] at hu3'
                    apply WP.spec_bind (max_spec w5 w6)
                    intro u4 hu4
                    have hu4' := max_rank w5.bv w6.bv
                    rw [←hu4] at hu4'
                    apply WP.spec_bind (max_spec w7 w8)
                    intro u5 hu5
                    have hu5' := max_rank w7.bv w8.bv
                    rw [←hu5] at hu5'
                    apply WP.spec_bind (max_spec u4 u5)
                    intro u6 hu6
                    have hu6' := max_rank u4.bv u5.bv
                    rw [←hu6] at hu6'
                    apply WP.spec_bind (max_spec u3 u6)
                    intro u7 hu7
                    have hu7' := max_rank u3.bv u6.bv
                    rw [←hu7] at hu7'
                    apply WP.spec_mono (NativeRoundedBoundsProof.bounds_complete w0 l7 u7)
                    intro r hr d hd
                    obtain ⟨_,hv,cl,cu⟩ := hr.2 d hd
                    refine ⟨hv,?_⟩
                    unfold eightCorners
                    exact ⟨
                      padded_corner d l7 u7 w1 _ cl cu (by omega) (by omega) (h1 w1 rfl).2,
                      padded_corner d l7 u7 w2 _ cl cu (by omega) (by omega) (h2 w2 rfl).2,
                      padded_corner d l7 u7 w3 _ cl cu (by omega) (by omega) (h3 w3 rfl).2,
                      padded_corner d l7 u7 w4 _ cl cu (by omega) (by omega) (h4 w4 rfl).2,
                      padded_corner d l7 u7 w5 _ cl cu (by omega) (by omega) (h5 w5 rfl).2,
                      padded_corner d l7 u7 w6 _ cl cu (by omega) (by omega) (h6 w6 rfl).2,
                      padded_corner d l7 u7 w7 _ cl cu (by omega) (by omega) (h7 w7 rfl).2,
                      padded_corner d l7 u7 w8 _ cl cu (by omega) (by omega) (h8 w8 rfl).2⟩

/-- Coverage of two affine endpoint values implies coverage of every
    affine interior value, with no sign restriction on the slope. -/
theorem affine_enclosed (d : Bounded) (a b x k z : ℝ) (hx : a≤x ∧ x≤b)
    (ha : encloses d (a*k+z)) (hb : encloses d (b*k+z)) : encloses d (x*k+z) := by
  by_cases hk : 0≤k
  · exact ⟨ha.1.trans (add_le_add_left (mul_le_mul_of_nonneg_right hx.1 hk) z),
      (add_le_add_left (mul_le_mul_of_nonneg_right hx.2 hk) z).trans hb.2⟩
  · have hk' : k≤0 := le_of_lt (lt_of_not_ge hk)
    exact ⟨hb.1.trans (add_le_add_left (mul_le_mul_of_nonpos_right hx.2 hk') z),
      (add_le_add_left (mul_le_mul_of_nonpos_right hx.1 hk') z).trans ha.2⟩

/-- Successive affine interpolation in each of the three coordinates
    establishes the real FMA enclosure, including mixed signs. -/
theorem fma_corners (a b c d : Bounded) (x y z : ℝ) (hx : encloses a x) (hy : encloses b y)
    (hz : encloses c z) (h : eightCorners a b c d) : encloses d (x*y+z) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  have hc (p : ℝ) (hl : encloses d (p+realValue c.lower.bv))
      (hu : encloses d (p+realValue c.upper.bv)) : encloses d (p+z) :=
    ⟨hl.1.trans (add_le_add_right hz.1 p), (add_le_add_right hz.2 p).trans hu.2⟩
  apply affine_enclosed d _ _ x y z hx
  · rw [mul_comm]
    apply affine_enclosed d _ _ y _ z hy
    · rw [mul_comm]; exact hc _ h1 h2
    · rw [mul_comm]; exact hc _ h3 h4
  · rw [mul_comm]
    apply affine_enclosed d _ _ y _ z hy
    · rw [mul_comm]; exact hc _ h5 h6
    · rw [mul_comm]; exact hc _ h7 h8

/-- Public successful-result FMA enclosure for all three real operands. -/
theorem fma_numerical (a b c : Bounded) : rounded_ssa.BoundedWord.fma a b c ⦃ r =>
    ∀ d, r=some d → NativeRoundedBoundsProof.valid d ∧
      (∀ x y z : ℝ, encloses a x → encloses b y → encloses c z → encloses d (x*y+z)) ⦄ := by
  apply WP.spec_mono (fma_hull_corners a b c)
  intro r hr d hd
  obtain ⟨hv,h⟩ := hr d hd
  exact ⟨hv,fun x y z hx hy hz => fma_corners a b c d x y z hx hy hz h⟩

/-- The nonnegative square root in min-subnormal units decodes exactly to
    the real square root. A negative sign can survive only for signed zero. -/
theorem signed_sqrt_real (x : BinaryParts) (h : ¬ (x.negative = true ∧ x.coefficient.val ≠ 0)) :
    (if x.negative then -(Real.sqrt (scaledMagnitude x*2^1074)/scale)
      else Real.sqrt (scaledMagnitude x*2^1074)/scale) = Real.sqrt (scaledSigned x/scale) := by
  have hm : 0 ≤ scaledMagnitude x := by unfold scaledMagnitude; positivity
  have hs : 0 < scale := by unfold scale; positivity
  have hsign : scaledSigned x = if x.negative then -scaledMagnitude x else scaledMagnitude x := by
    unfold scaledSigned scaledMagnitude signedScaled signedCoeff
    cases x.negative <;> simp [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [← show scale = (2:ℝ)^1074 by unfold scale; rfl, hsign]
  cases hn : x.negative
  · simp only [Bool.false_eq_true,ite_false]
    rw [Real.sqrt_mul hm, Real.sqrt_div hm]
    have he : Real.sqrt scale ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
    have hsq := Real.sq_sqrt hs.le
    apply (eq_div_iff he).2
    rw [div_mul_eq_mul_div, mul_assoc, ←pow_two, hsq, mul_div_cancel_right₀ _ hs.ne']
  · have hz : x.coefficient.val = 0 := by simpa [hn] using h
    have hmz : scaledMagnitude x = 0 := by simp [scaledMagnitude,hz]
    simp [hmz]

/-- The actual native sqrt result satisfies numerical neighbour comparisons
    and excludes a negative nonzero operand whenever it succeeds. -/
theorem sqrt_word_neighbors (a w : U64) (h : sqrtPost a.val (some w))
    (hf : finite w.bv) : neighbors (Real.sqrt (realValue a.bv)) w := by
  obtain ⟨x,hx,h⟩ := h
  cases x with
  | none => contradiction
  | some x =>
    by_cases hn : x.negative = true ∧ x.coefficient.val ≠ 0
    · simp [hn] at h
    · simp only [hn,ite_false] at h
      obtain ⟨k,hk,hw⟩ := h
      have hh := nearest_word_neighbors _ k (magnitude_nearest _ _ hk) x.negative w.bv hf
        (packed_rank w k hk.2.1 _ hw)
      dsimp only at hh
      rw [signed_sqrt_real x hn,parts_real a x hx] at hh
      exact hh

/-- Native square root endpoint, before outward padding. -/
theorem sqrt_endpoint (a : U64) : rounded_arithmetic.rounded_sqrt_words a ⦃ r =>
    ∀ w, r=some w → finite w.bv → neighbors (Real.sqrt (realValue a.bv)) w ⦄ := by
  apply WP.spec_mono (rounded_sqrt_words_spec a)
  intro r hr w hw hf
  rw [hw] at hr
  exact sqrt_word_neighbors a w hr hf

/-- The native derivative domain guard rejects a lower bound at or below
    zero. Success encloses the root of every enclosed real operand. -/
theorem sqrt_numerical (a : Bounded) : rounded_ssa.BoundedWord.sqrt a ⦃ r =>
    (realValue a.lower.bv ≤ 0 → r=none) ∧
    ∀ d, r=some d → NativeRoundedBoundsProof.valid d ∧ 0 < realValue a.lower.bv ∧
      (∀ x : ℝ, encloses a x → 0 < x ∧ encloses d (Real.sqrt x)) ⦄ := by
  unfold rounded_ssa.BoundedWord.sqrt
  apply WP.spec_bind (positive_numerical a)
  intro p hp
  cases p with
  | false => exact (WP.spec_ok _).mpr ⟨fun _ => rfl,by intro d hd; contradiction⟩
  | true =>
    have hp' := hp.mp rfl
    apply WP.spec_bind (sqrt_endpoint a.estimate)
    intro re he
    cases re with
    | none => exact (WP.spec_ok _).mpr ⟨fun _ => rfl,by intro d hd; contradiction⟩
    | some e =>
      dsimp only
      apply WP.spec_bind (sqrt_endpoint a.lower)
      intro rl hl
      cases rl with
      | none => exact (WP.spec_ok _).mpr ⟨fun _ => rfl,by intro d hd; contradiction⟩
      | some l =>
        dsimp only
        apply WP.spec_bind (sqrt_endpoint a.upper)
        intro ru hu
        cases ru with
        | none => exact (WP.spec_ok _).mpr ⟨fun _ => rfl,by intro d hd; contradiction⟩
        | some u =>
          dsimp only
          apply WP.spec_mono (bounds_numerical e l u)
          intro r hr
          refine ⟨fun h => (not_le_of_gt hp' h).elim,?_⟩
          intro d hd
          obtain ⟨hfl,hfu⟩ := bounds_input_finite e l u r hr.1 d hd
          obtain ⟨_,hv,_,hb⟩ := hr.2 d hd
          refine ⟨hv,hp',fun x hx => ⟨hp'.trans_le hx.1,?_⟩⟩
          exact hb _ _ _ (hl l rfl hfl).1 (hu u rfl hfu).2 (Real.sqrt_le_sqrt hx.1) (Real.sqrt_le_sqrt hx.2)

end AxiomADResearch.NativeRoundedFmaSqrt
