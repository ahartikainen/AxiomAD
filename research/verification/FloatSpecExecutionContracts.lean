import FloatSpecContracts
import CertifiedJetArithmetic
import FloatFormatCertificate

namespace AxiomADResearch.FloatSpecExecutionContracts
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open FloatSpecRoundingBudget
open CertifiedJetArithmetic
open FloatSpec.Core.Defs

/-- The arithmetic provider for FloatSpec's unbounded-above FLT rounding
    model. It is not a finite machine provider: IEEE overflow must be
    excluded separately at each actual operation. -/
noncomputable def modelArithmetic (p e : Int) (hp : 0 < p) : Arithmetic where
  plus x y := ⟨roundNearest p e (x+y),budget p e (x+y),round_error p e hp _⟩
  times x y := ⟨roundNearest p e (x*y),budget p e (x*y),round_error p e hp _⟩
  negative x := exactLocal (-x)

theorem model_mixed_sound (p e : Int) (hp : 0 < p) (inputs : Fin n → Jet)
    (reported : ∀ i, Enclosure (inputs i)) (expr : Expr n) :
    Enclosed (evaluate (modelArithmetic p e hp) inputs reported expr) :=
  evaluation_sound _ inputs reported expr

/-- Format parameters are explicit, keeping storage formats distinct from
    the exponent bias used by the compatibility decoder. -/
def parameters : FloatFormatCertificate.Format → Int × Int
  | .binary16 => (11,16) | .bfloat16 => (8,128)
  | .binary32 => (24,128) | .binary64 => (53,1024)

set_option exponentiation.threshold 2048 in
/-- The executable rational check uses exactly the same normal/subnormal
    budget as the mathematical FloatSpec proof, for all four formats. -/
theorem budget_cast (f : FloatFormatCertificate.Format) (q : ℚ) :
    (FloatFormatCertificate.budget f q : ℝ) =
      budget (parameters f).1 (parameters f).2 (q : ℝ) := by
  cases f <;> norm_num [FloatFormatCertificate.budget,FloatFormatCertificate.precision,
    FloatFormatCertificate.bias,FloatFormatCertificate.fractionBits,parameters,
    budget,unitRoundoff,halfSubnormal,Rat.cast_max,Rat.cast_abs,Rat.cast_div,Rat.cast_pow,zpow_neg] <;> congr 1 <;> ring

/-- Square root is covered on the model's finite nonnegative branch,
    including either signed zero. This uses the actual FloatSpec theorem. -/
theorem sqrt_error {p e : Int} [Prec_gt_0 p] [Prec_lt_emax p e]
    (x : BinarySingleNaN.binary_float p e)
    (hx : (match x with
      | .B754_zero _ => true
      | .B754_finite false _ _ _ _ => true
      | _ => false) = true) :
    BinarySingleNaN.is_finite (BinarySingleNaN.Bsqrt RoundingMode.RNE x) = true ∧
      |BinarySingleNaN.B2R (BinarySingleNaN.Bsqrt RoundingMode.RNE x) - Real.sqrt (BinarySingleNaN.B2R x)| ≤
        budget p e (Real.sqrt (BinarySingleNaN.B2R x)) := by
  have h := BinarySingleNaN.Bsqrt_correct RoundingMode.RNE x
  refine ⟨h.2.1.trans hx,?_⟩
  rw [h.1]
  exact round_error p e (Prec_gt_0.pos (prec := p)) _

open FloatSpec.IEEE754.Native

/-- A proof-carrying model has no hidden invalid finite values. -/
theorem carrier_roundtrip {p e : Int} (x : BinarySingleNaNFloat p e) :
    BinarySingleNaN.SF2B (BinarySingleNaN.B2SF x)
      (validBinarySingleNaNStandardFloat_binarySingleNaNFloatToStandardFloat x) = x := by
  cases x <;> rfl

/-- The standard representation uniquely determines the proof-carrying value. -/
theorem carrier_inj {p e : Int} {x y : BinarySingleNaNFloat p e}
    (h : BinarySingleNaN.B2SF x = BinarySingleNaN.B2SF y) : x = y := by
  cases x <;> cases y <;> simp_all [BinarySingleNaN.B2SF,binarySingleNaNFloatToStandardFloat]

section Model64
local instance : Prec_gt_0 (53 : Int) := ⟨by decide⟩
local instance : Prec_lt_emax (53 : Int) (1024 : Int) := ⟨by decide⟩

/-- Decode the canonical Lean IEEE model into the proof-carrying carrier. -/
def fromModel64 (x : Float.Model) : BinarySingleNaNFloat 53 1024 :=
  BinarySingleNaN.SF2B (standardFloatOfModel64 x) (validStandardFloatOfModel64 x)

theorem to_from64 (x : Float.Model) : model64OfBinarySingleNaNFloat (fromModel64 x) = x := by
  rw [model64OfBinarySingleNaNFloat_eq_model64OfStandardFloat]
  change model64OfStandardFloat (BinarySingleNaN.B2SF (fromModel64 x)) = x
  rw [fromModel64,BinarySingleNaN.B2SF_SF2B,model64OfStandardFloat_standardFloatOfModel64]

theorem from_to64 (x : BinarySingleNaNFloat 53 1024) : fromModel64 (model64OfBinarySingleNaNFloat x) = x := by
  apply carrier_inj
  rw [fromModel64,BinarySingleNaN.B2SF_SF2B,model64OfBinarySingleNaNFloat_eq_model64OfStandardFloat]
  exact standardFloatOfModel64_model64OfStandardFloat _ (validBinarySingleNaNStandardFloat_binarySingleNaNFloatToStandardFloat x)

theorem add64_correspondence (x y : Float.Model) :
    fromModel64 (Float.Model.add x y) = BinarySingleNaN.Bplus RoundingMode.RNE (fromModel64 x) (fromModel64 y) := by
  have h := FloatSpec.IEEE754.LeanFloat.model64OfBinarySingleNaNFloat_Bplus_RNE (fromModel64 x) (fromModel64 y)
  simpa only [to_from64,from_to64] using congrArg fromModel64 h.symm

theorem sub64_correspondence (x y : Float.Model) :
    fromModel64 (Float.Model.sub x y) = BinarySingleNaN.Bminus RoundingMode.RNE (fromModel64 x) (fromModel64 y) := by
  have h := FloatSpec.IEEE754.LeanFloat.model64OfBinarySingleNaNFloat_Bminus_RNE (fromModel64 x) (fromModel64 y)
  simpa only [to_from64,from_to64] using congrArg fromModel64 h.symm

theorem mul64_correspondence (x y : Float.Model) :
    fromModel64 (Float.Model.mul x y) = BinarySingleNaN.Bmult RoundingMode.RNE (fromModel64 x) (fromModel64 y) := by
  have h := FloatSpec.IEEE754.LeanFloat.model64OfBinarySingleNaNFloat_Bmult_RNE (fromModel64 x) (fromModel64 y)
  simpa only [to_from64,from_to64] using congrArg fromModel64 h.symm

theorem div64_correspondence (x y : Float.Model) :
    fromModel64 (Float.Model.div x y) = BinarySingleNaN.Bdiv RoundingMode.RNE (fromModel64 x) (fromModel64 y) := by
  have h := FloatSpec.IEEE754.LeanFloat.model64OfBinarySingleNaNFloat_Bdiv_RNE (fromModel64 x) (fromModel64 y)
  simpa only [to_from64,from_to64] using congrArg fromModel64 h.symm

theorem sqrt64_correspondence (x : Float.Model) :
    fromModel64 (Float.Model.sqrt x) = BinarySingleNaN.Bsqrt RoundingMode.RNE (fromModel64 x) := by
  have h := FloatSpec.IEEE754.LeanFloat.model64OfBinarySingleNaNFloat_Bsqrt_RNE (fromModel64 x)
  simpa only [to_from64,from_to64] using congrArg fromModel64 h.symm

end Model64

section Model32
local instance : Prec_gt_0 (24 : Int) := ⟨by decide⟩
local instance : Prec_lt_emax (24 : Int) (128 : Int) := ⟨by decide⟩

/-- Decode the canonical Lean IEEE model into the proof-carrying carrier. -/
def fromModel32 (x : Float32.Model) : BinarySingleNaNFloat 24 128 :=
  BinarySingleNaN.SF2B (standardFloatOfModel32 x) (validStandardFloatOfModel32 x)

theorem to_from32 (x : Float32.Model) : model32OfBinarySingleNaNFloat (fromModel32 x) = x := by
  rw [model32OfBinarySingleNaNFloat_eq_model32OfStandardFloat]
  change model32OfStandardFloat (BinarySingleNaN.B2SF (fromModel32 x)) = x
  rw [fromModel32,BinarySingleNaN.B2SF_SF2B,model32OfStandardFloat_standardFloatOfModel32]

theorem from_to32 (x : BinarySingleNaNFloat 24 128) : fromModel32 (model32OfBinarySingleNaNFloat x) = x := by
  apply carrier_inj
  rw [fromModel32,BinarySingleNaN.B2SF_SF2B,model32OfBinarySingleNaNFloat_eq_model32OfStandardFloat]
  exact standardFloatOfModel32_model32OfStandardFloat _ (validBinarySingleNaNStandardFloat_binarySingleNaNFloatToStandardFloat x)

theorem add32_correspondence (x y : Float32.Model) :
    fromModel32 (Float32.Model.add x y) = BinarySingleNaN.Bplus RoundingMode.RNE (fromModel32 x) (fromModel32 y) := by
  have h := FloatSpec.IEEE754.LeanFloat.model32OfBinarySingleNaNFloat_Bplus_RNE (fromModel32 x) (fromModel32 y)
  simpa only [to_from32,from_to32] using congrArg fromModel32 h.symm

theorem sub32_correspondence (x y : Float32.Model) :
    fromModel32 (Float32.Model.sub x y) = BinarySingleNaN.Bminus RoundingMode.RNE (fromModel32 x) (fromModel32 y) := by
  have h := FloatSpec.IEEE754.LeanFloat.model32OfBinarySingleNaNFloat_Bminus_RNE (fromModel32 x) (fromModel32 y)
  simpa only [to_from32,from_to32] using congrArg fromModel32 h.symm

theorem mul32_correspondence (x y : Float32.Model) :
    fromModel32 (Float32.Model.mul x y) = BinarySingleNaN.Bmult RoundingMode.RNE (fromModel32 x) (fromModel32 y) := by
  have h := FloatSpec.IEEE754.LeanFloat.model32OfBinarySingleNaNFloat_Bmult_RNE (fromModel32 x) (fromModel32 y)
  simpa only [to_from32,from_to32] using congrArg fromModel32 h.symm

theorem div32_correspondence (x y : Float32.Model) :
    fromModel32 (Float32.Model.div x y) = BinarySingleNaN.Bdiv RoundingMode.RNE (fromModel32 x) (fromModel32 y) := by
  have h := FloatSpec.IEEE754.LeanFloat.model32OfBinarySingleNaNFloat_Bdiv_RNE (fromModel32 x) (fromModel32 y)
  simpa only [to_from32,from_to32] using congrArg fromModel32 h.symm

theorem sqrt32_correspondence (x : Float32.Model) :
    fromModel32 (Float32.Model.sqrt x) = BinarySingleNaN.Bsqrt RoundingMode.RNE (fromModel32 x) := by
  have h := FloatSpec.IEEE754.LeanFloat.model32OfBinarySingleNaNFloat_Bsqrt_RNE (fromModel32 x)
  simpa only [to_from32,from_to32] using congrArg fromModel32 h.symm

end Model32

end AxiomADResearch.FloatSpecExecutionContracts
