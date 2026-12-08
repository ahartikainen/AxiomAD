import FloatSpec.src.IEEE754.Decoder
import FloatSpec.src.IEEE754.LeanFloat
import FloatSpec.src.Prop.Relative
import Binary64Certificate

namespace AxiomADResearch.FloatSpecDecoderBridge

-- Keep the precise simp sets used in bit and digit proofs.
-- This is a style preference only; warningAsError remains enabled.
set_option linter.preferSimp false
open Binary64Certificate
open FloatSpec.Core.Defs

/-- The bit-width conventions of the compatibility decoder. -/
theorem binary64_widths : mant_width 53 = 52 ∧ exp_width 1023 = 11 := by
  decide

/-- The two decoders extract identical fields from every machine word. -/
theorem split_fields (w : UInt64) :
    split_bits 52 11 (w.toNat : Int) =
      let b := fromBits ⟨w.toNat,w.toNat_lt⟩
      (b.negative, (b.fraction.val : Int), (b.exponent.val : Int)) := by
  simp [split_bits, fromBits, Int.natCast_emod, Int.natCast_ediv]

/-- Compare constructor-level semantics before forgetting nonfinite values. -/
def expected (b : Fields) : FullFloat :=
  if b.exponent.val = 2047 then
    if b.fraction.val = 0 then .F754_infinity b.negative
    else .F754_nan b.negative b.fraction.val
  else if b.exponent.val = 0 then
    if b.fraction.val = 0 then .F754_zero b.negative
    else .F754_finite b.negative b.fraction.val (-1074)
  else .F754_finite b.negative (4503599627370496 + b.fraction.val)
    ((b.exponent.val : Int) - 1075)

/-- Agreement covers all finite, zero, infinite and NaN bit patterns. -/
theorem decode_fields (w : UInt64) :
    (Binary64.ofBits w).val = expected (fromBits ⟨w.toNat,w.toNat_lt⟩) := by
  have hw : (w.toNat : Int) % 18446744073709551616 = (w.toNat : Int) := by
    apply Int.emod_eq_of_lt (by positivity)
    exact_mod_cast w.toNat_lt
  unfold Binary64.ofBits bits_to_binary
  rw [binary64_widths.1, binary64_widths.2]
  norm_num only [Nat.reduceAdd, Nat.reducePow, Int.reducePow, Int.reduceSub, Int.reduceMul] at *
  rw [hw, split_fields]
  let b := fromBits ⟨w.toNat,w.toNat_lt⟩
  change (if (b.exponent.val : Int) = 2047 then
    if (b.fraction.val : Int) = 0 then FF2B (prec:=53) (emax:=1023) (.F754_infinity b.negative)
    else FF2B (.F754_nan b.negative (b.fraction.val : Int).toNat)
    else if (b.exponent.val : Int) = 0 then
      if (b.fraction.val : Int) = 0 then FF2B (.F754_zero b.negative)
      else FF2B (.F754_finite b.negative (b.fraction.val : Int).toNat (-1074))
    else FF2B (.F754_finite b.negative (4503599627370496 + (b.fraction.val : Int)).toNat
      ((b.exponent.val : Int) - 1023 - 52))).val = expected b
  have hcast : ∀ n : Nat, (n : Int) = 2047 ↔ n = 2047 := by grind
  have hexp : (b.exponent.val : Int) - 1023 - 52 = (b.exponent.val : Int) - 1075 := by grind
  have hmant : (4503599627370496 + (b.fraction.val : Int)).toNat =
      4503599627370496 + b.fraction.val := by grind
  simp only [hcast, Int.natCast_eq_zero, Int.toNat_natCast, hexp, hmant]
  by_cases he : b.exponent.val = 2047 <;> by_cases hz : b.exponent.val = 0 <;>
    by_cases hm : b.fraction.val = 0 <;> simp [expected, he, hz, hm, FF2B]

/-- Finite classification agrees with the rational rejection policy. -/
theorem finite_fields (w : UInt64) :
    is_finite_B (Binary64.ofBits w) = (decode (fromBits ⟨w.toNat,w.toNat_lt⟩)).isSome := by
  unfold is_finite_B
  rw [decode_fields]
  let b := fromBits ⟨w.toNat,w.toNat_lt⟩
  change is_finite_FF (expected b) = (decode b).isSome
  by_cases he : b.exponent.val = 2047 <;> by_cases hz : b.exponent.val = 0 <;>
    by_cases hm : b.fraction.val = 0 <;> simp [expected, decode, he, hz, hm, is_finite_FF]

set_option exponentiation.threshold 2048 in
/-- The rational interpretation equals the real interpretation, not merely
    the decoded constructor. Nonfinite values are deliberately excluded. -/
theorem expected_real (b : Fields) (hf : b.exponent.val ≠ 2047) :
    FF2R 2 (expected b) = ((if b.negative then -magnitude b else magnitude b : ℚ) : ℝ) := by
  have hsub : (2 : ℝ)^(-1074 : Int) = ((2 : ℝ)^ (1074 : Nat))⁻¹ := by
    rw [show (-1074 : Int) = -(1074 : Int) by decide, zpow_neg]
    rfl
  have hnorm : (2 : ℝ)^((b.exponent.val : Int)-1075) =
      (2 : ℝ)^b.exponent.val / (2 : ℝ)^(1075 : Nat) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rfl
  by_cases he : b.exponent.val = 0
  · by_cases hm : b.fraction.val = 0
    · simp [expected, magnitude, he, hm, FF2R]
    · cases hs : b.negative <;>
        simp [expected, magnitude, he, hm, hs, FF2R,
          hsub, div_eq_mul_inv]
  · cases hs : b.negative <;>
      simp [expected, magnitude, hf, he, hs, FF2R,
        hnorm, div_eq_mul_inv, mul_assoc]; ring

/-- All admitted exact rationals are the real values of the corresponding
    FloatSpec bit decoder. The premise is a checked decode, not an oracle. -/
theorem real_of_decode (w : UInt64) (q : ℚ)
    (h : decode (fromBits ⟨w.toNat,w.toNat_lt⟩) = some q) :
    Binary64.toReal w = (q : ℝ) := by
  unfold Binary64.toReal B2R
  rw [decode_fields]
  let b := fromBits ⟨w.toNat,w.toNat_lt⟩
  change decode b = some q at h
  have hf : b.exponent.val ≠ 2047 := by
    intro he
    simp [decode, he] at h
  have hq : (if b.negative then -magnitude b else magnitude b) = q := by
    simpa [decode, hf] using h
  rw [expected_real b hf, hq]

open Std.Do in
/-- The subnormal mantissa/exponent bound, specialized from FloatSpec's
    Bits.lean helper (FloatSpec, Apache-2.0). -/
private theorem subnormal_bounded64 (m : Nat) (hm : m < 4503599627370496) :
    specFloat_bounded (prec:=53) (emax:=1024) m (-1074) = true := by
  have ht := FloatSpec.Core.Digits.Zdigits_le_Zpower (beta:=2)
    (x := (m : Int)) (e := 52) (by decide)
  simp only [PostCond.noThrow, pure] at ht
  have hd : FloatSpec.Core.Digits.Zdigits 2 (m : Int) ≤ 52 := by
    apply ht
    constructor
    · decide
    · norm_num
      exact_mod_cast hm
  unfold specFloat_bounded canonical_mantissa
  simp [FLT_exp, FloatSpec.Core.FLT.FLT_exp]
  grind

open Std.Do in
/-- Normal finite mantissas in binary64 have exactly 53 binary digits.
    Specialized from FloatSpec's Bits.lean helper (Apache-2.0). -/
private theorem normal_bounded64 (m : Nat) (e : Int)
    (hl : 4503599627370496 ≤ m) (hu : m < 9007199254740992)
    (he : -1074 ≤ e) (heu : e ≤ 971) :
    specFloat_bounded (prec:=53) (emax:=1024) m e = true := by
  have ht := FloatSpec.Core.Digits.Zdigits_unique_from_nonzero_payload (beta:=2)
    (n := (m : Int)) (e := 53) (by decide)
  simp only [PostCond.noThrow, pure] at ht
  have hd : FloatSpec.Core.Digits.Zdigits 2 (m : Int) = 53 := by
    apply ht
    refine ⟨?_, ?_, ?_⟩
    · grind
    · norm_num
      exact_mod_cast hl
    · norm_num
      exact_mod_cast hu
  unfold specFloat_bounded canonical_mantissa
  simp [FLT_exp, FloatSpec.Core.FLT.FLT_exp, hd, he, heu]

/-- Prove representability in the real proof-carrying IEEE binary64 carrier
    (exponent limit 1024). The compatibility decoder uses bias 1023 instead. -/
theorem expected_valid (b : Fields) :
    validBinarySingleNaNStandardFloat (prec:=53) (emax:=1024) (FF2SF (expected b)) = true := by
  have hm := b.fraction.isLt
  have he := b.exponent.isLt
  by_cases hn : b.exponent.val = 2047
  · by_cases hz : b.fraction.val = 0 <;> simp [expected, hn, hz, FF2SF, validBinarySingleNaNStandardFloat]
  · by_cases hz : b.exponent.val = 0
    · by_cases hf : b.fraction.val = 0
      · simp [expected, hz, hf, FF2SF, validBinarySingleNaNStandardFloat]
      · have hb := subnormal_bounded64 _ hm
        have hp : 0 < b.fraction.val := Nat.pos_of_ne_zero hf
        simp [expected, hz, hf, FF2SF, validBinarySingleNaNStandardFloat, hp, hb]
    · have hp : 0 < 4503599627370496 + b.fraction.val := by grind
      have hb := normal_bounded64 (4503599627370496 + b.fraction.val)
        ((b.exponent.val : Int)-1075) (by grind) (by grind) (by grind) (by grind)
      simp [expected, hn, hz, FF2SF, validBinarySingleNaNStandardFloat, hp, hb]

/-- Every input word can be converted without an assumed validity witness.
    NaN payloads are intentionally canonicalized by the SingleNaN carrier. -/
def proofCarrying (w : UInt64) : BinarySingleNaNFloat 53 1024 :=
  BinarySingleNaN.SF2B (FF2SF (expected (fromBits ⟨w.toNat,w.toNat_lt⟩))) (expected_valid _)

theorem proofCarrying_finite (w : UInt64) :
    BinarySingleNaN.is_finite (proofCarrying w) = (decode (fromBits ⟨w.toNat,w.toNat_lt⟩)).isSome := by
  rw [proofCarrying, BinarySingleNaN.is_finite_SF2B, is_finite_FF2SF]
  rw [← decode_fields]
  exact finite_fields w

theorem proofCarrying_real (w : UInt64) (q : ℚ)
    (h : decode (fromBits ⟨w.toNat,w.toNat_lt⟩) = some q) :
    BinarySingleNaN.B2R (proofCarrying w) = (q : ℝ) := by
  rw [proofCarrying, BinarySingleNaN.B2R_SF2B, SF2R_FF2SF]
  rw [← decode_fields]
  exact real_of_decode w q h

end AxiomADResearch.FloatSpecDecoderBridge

namespace AxiomADResearch.FloatSpecRoundingBudget

/-- The unbounded-above FLT format used in FloatSpec's IEEE rounding
    correctness theorems. Its minimum exponent is 3 - emax - prec.
    Overflow is checked separately, before interpreting a machine result. -/
noncomputable def roundNearest (prec emax : Int) (x : ℝ) : ℝ :=
  FloatSpec.Core.Generic_fmt.roundR 2 (FLT_exp (3 - emax - prec) prec)
    (rnd_of_mode RoundingMode.RNE) x

noncomputable def unitRoundoff (prec : Int) : ℝ := (1/2) * (2 : ℝ)^(-prec + 1)
noncomputable def halfSubnormal (prec emax : Int) : ℝ := (1/2) * (2 : ℝ)^(3-emax-prec)
noncomputable def budget (prec emax : Int) (x : ℝ) : ℝ :=
  max (unitRoundoff prec * |x|) (halfSubnormal prec emax)

/-- Normal or subnormal rounding error, with no global assumption about
    native floating-point operations. The two errors are mutually exclusive. -/
theorem round_error (prec emax : Int) (hp : 0 < prec) (x : ℝ) :
    |roundNearest prec emax x - x| ≤ budget prec emax x := by
  obtain ⟨eps, eta, heps, heta, he, hr⟩ :=
    error_N_FLT (beta := 2) (3-emax-prec) prec (by norm_num) hp
      (fun t : Int => !(decide (2 ∣ t))) x
  change |eps| ≤ unitRoundoff prec at heps
  change |eta| ≤ halfSubnormal prec emax at heta
  change roundNearest prec emax x = x * (1 + eps) + eta at hr
  rw [hr]
  rcases mul_eq_zero.mp he with hz | hz
  · rw [hz]
    rw [show x * (1 + 0) + eta - x = eta by ring]
    exact heta.trans (le_max_right _ _)
  · rw [hz]
    rw [show x * (1 + eps) + 0 - x = x*eps by ring, abs_mul]
    exact (by
      calc
        |x| * |eps| ≤ |x| * unitRoundoff prec :=
          mul_le_mul_of_nonneg_left heps (abs_nonneg x)
        _ = unitRoundoff prec * |x| := mul_comm _ _
        _ ≤ budget prec emax x := le_max_left _ _)

/-- This condition is the exact non-overflow branch of the IEEE model,
    not a claim that arbitrary real arguments fit in a machine float. -/
noncomputable def inRange (prec emax : Int) (x : ℝ) : Prop :=
  FloatSpec.Core.Raux.Rlt_bool |roundNearest prec emax x|
    (FloatSpec.Core.Raux.bpow 2 emax) = true

section Model
variable {p e : Int} [Prec_gt_0 p] [Prec_lt_emax p e]
local notation "V" => BinarySingleNaN.B2R
local notation "F" => BinarySingleNaN.is_finite
local notation "RN" => RoundingMode.RNE

/-- An arithmetic output bound combines the actual proof-carrying model's
    rounding theorem with the generic FLT error theorem. -/
theorem add_error (x y : BinarySingleNaN.binary_float p e)
    (hx : F x = true) (hy : F y = true) (h : inRange p e (V x + V y)) :
    F (BinarySingleNaN.Bplus RN x y) = true ∧
    |V (BinarySingleNaN.Bplus RN x y) - (V x + V y)| ≤ budget p e (V x + V y) := by
  have hs := BinarySingleNaN.Bplus_correct RN x y hx hy
  unfold inRange roundNearest at h
  rw [ite_eq_left h] at hs
  exact ⟨hs.2.1, by rw [hs.1]; exact round_error p e (Prec_gt_0.pos (prec := p)) _⟩

/-- RNE sub in the proof-carrying model, on the finite non-overflow branch. -/
theorem sub_error (x y : BinarySingleNaN.binary_float p e)
    (hx : F x = true) (hy : F y = true)
    (h : inRange p e (V x - V y)) :
    F (BinarySingleNaN.Bminus RN x y) = true ∧
    |V (BinarySingleNaN.Bminus RN x y) - (V x - V y)| ≤ budget p e (V x - V y) := by
  have hs := BinarySingleNaN.Bminus_correct RN x y hx hy
  unfold inRange roundNearest at h
  rw [ite_eq_left h] at hs
  exact ⟨hs.2.1, by rw [hs.1]; exact round_error p e (Prec_gt_0.pos (prec := p)) _⟩

/-- RNE mul in the proof-carrying model, on the finite non-overflow branch. -/
theorem mul_error (x y : BinarySingleNaN.binary_float p e)
    (hx : F x = true) (hy : F y = true)
    (h : inRange p e (V x * V y)) :
    F (BinarySingleNaN.Bmult RN x y) = true ∧
    |V (BinarySingleNaN.Bmult RN x y) - (V x * V y)| ≤ budget p e (V x * V y) := by
  have hs := BinarySingleNaN.Bmult_correct RN x y
  unfold inRange roundNearest at h
  rw [ite_eq_left h] at hs
  exact ⟨by simpa [hx, hy] using hs.2.1, by rw [hs.1]; exact round_error p e (Prec_gt_0.pos (prec := p)) _⟩

/-- RNE div in the proof-carrying model, on the finite non-overflow branch. -/
theorem div_error (x y : BinarySingleNaN.binary_float p e)
    (hx : F x = true) (hy : V y ≠ 0)
    (h : inRange p e (V x / V y)) :
    F (BinarySingleNaN.Bdiv RN x y) = true ∧
    |V (BinarySingleNaN.Bdiv RN x y) - (V x / V y)| ≤ budget p e (V x / V y) := by
  have hs := BinarySingleNaN.Bdiv_correct RN x y hy
  unfold inRange roundNearest at h
  rw [ite_eq_left h] at hs
  exact ⟨by simpa [hx] using hs.2.1, by rw [hs.1]; exact round_error p e (Prec_gt_0.pos (prec := p)) _⟩

/-- RNE fma in the proof-carrying model, on the finite non-overflow branch. -/
theorem fma_error (x y z : BinarySingleNaN.binary_float p e)
    (hx : F x = true) (hy : F y = true) (hz : F z = true)
    (h : inRange p e (V x * V y + V z)) :
    F (BinarySingleNaN.Bfma RN x y z) = true ∧
    |V (BinarySingleNaN.Bfma RN x y z) - (V x * V y + V z)| ≤ budget p e (V x * V y + V z) := by
  have hs := BinarySingleNaN.Bfma_correct RN x y z hx hy hz
  unfold inRange roundNearest at h
  rw [ite_eq_left h] at hs
  exact ⟨hs.2.1, by rw [hs.1]; exact round_error p e (Prec_gt_0.pos (prec := p)) _⟩

end Model

/-- Error propagation across a narrowing or widening conversion sequence.
    Each bound is evaluated at the actual argument of that rounding. -/
theorem two_rounds (p₁ e₁ p₂ e₂ : Int) (h₁ : 0 < p₁) (h₂ : 0 < p₂) (x : ℝ) :
    |roundNearest p₂ e₂ (roundNearest p₁ e₁ x) - x| ≤
      budget p₂ e₂ (roundNearest p₁ e₁ x) + budget p₁ e₁ x := by
  calc
    _ ≤ |roundNearest p₂ e₂ (roundNearest p₁ e₁ x) - roundNearest p₁ e₁ x| +
        |roundNearest p₁ e₁ x - x| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (round_error _ _ h₂ _) (round_error _ _ h₁ _)

/-- Each format uses the same theorem with its precision and exponent limit.
    These are the mathematical rounding maps, not native Rust implementations. -/
theorem binary64_error (x : ℝ) :
    |roundNearest 53 1024 x - x| ≤ budget 53 1024 x :=
  round_error 53 1024 (by decide) x

theorem binary32_error (x : ℝ) :
    |roundNearest 24 128 x - x| ≤ budget 24 128 x :=
  round_error 24 128 (by decide) x

theorem binary16_error (x : ℝ) :
    |roundNearest 11 16 x - x| ≤ budget 11 16 x :=
  round_error 11 16 (by decide) x

theorem bfloat16_error (x : ℝ) :
    |roundNearest 8 128 x - x| ≤ budget 8 128 x :=
  round_error 8 128 (by decide) x

/-- Rounding after approximate addition propagates operand errors as well as
    local rounding error. It applies to tangent and adjoint accumulations. -/
theorem rounded_add_budget (p e : Int) (hp : 0 < p) (a b ah bh : ℝ) :
    |roundNearest p e (ah + bh) - (a+b)| ≤
      budget p e (ah+bh) + |ah-a| + |bh-b| := by
  calc
    _ ≤ |roundNearest p e (ah+bh) - (ah+bh)| + |(ah+bh)-(a+b)| := abs_sub_le _ _ _
    _ ≤ budget p e (ah+bh) + (|ah-a| + |bh-b|) := by
      apply add_le_add (round_error _ _ hp _)
      rw [show ah+bh-(a+b) = (ah-a)+(bh-b) by ring]
      exact abs_add_le _ _
    _ = _ := by ring

/-- Rounding after approximate multiplication propagates operand errors
    without an assumption about the magnitudes of unvisited real numbers. -/
theorem rounded_mul_budget (p e : Int) (hp : 0 < p) (a b ah bh : ℝ) :
    |roundNearest p e (ah*bh) - a*b| ≤
      budget p e (ah*bh) + |ah| * |bh-b| + |b| * |ah-a| := by
  calc
    _ ≤ |roundNearest p e (ah*bh) - ah*bh| + |ah*bh - a*b| := abs_sub_le _ _ _
    _ ≤ budget p e (ah*bh) + (|ah| * |bh-b| + |b| * |ah-a|) := by
      apply add_le_add (round_error _ _ hp _)
      rw [show ah*bh-a*b = ah*(bh-b)+b*(ah-a) by ring]
      simpa only [abs_mul] using abs_add_le (ah*(bh-b)) (b*(ah-a))
    _ = _ := by ring

end AxiomADResearch.FloatSpecRoundingBudget
