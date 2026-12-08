import FloatSpecContracts
import LogitRangeContracts

namespace AxiomADResearch.FloatSpecRangePrecision
open FloatSpecRoundingBudget LogitRangeContracts
open FloatSpec.Core.Defs
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096

local notation "RN" => roundNearest 53 1024

/-- The FloatSpec FLT model fixes a bounded dyadic exactly. Overflow of the
    finite IEEE type remains a separate condition. -/
theorem dyadic_exact64 (m e : Int) (hm : |m| < 2^53) (he : -1074 ≤ e) :
    RN ((m:ℝ)*(2:ℝ)^e) = (m:ℝ)*(2:ℝ)^e := by
  have hf : FloatSpec.Core.FLT.FLT_format 53 (-1074) 2 ((m:ℝ)*(2:ℝ)^e) := by
    refine ⟨⟨m,e⟩,rfl,?_,he⟩
    simpa [FloatSpec.Core.Zaux.Zpower] using hm
  have hg := FloatSpec.Core.FLT.generic_format_FLT (prec:=53) (emin:=-1074) 2 _ hf
  change FloatSpec.Core.Generic_fmt.generic_format 2 (FloatSpec.Core.FLT.FLT_exp 53 (-1074)) _ at hg
  unfold roundNearest
  apply FloatSpec.Core.Generic_fmt.roundR_generic 2 _ _ _ (by norm_num)
  exact hg

/-- Every finite binary32 significand/exponent pair fits binary64 without
    rounding. This is a model theorem, not a proof of the Rust cast. -/
theorem binary32_widening_exact (m e : Int) (hm : |m| < 2^24) (he : -149 ≤ e) :
    RN ((m:ℝ)*(2:ℝ)^e) = (m:ℝ)*(2:ℝ)^e :=
  dyadic_exact64 m e (hm.trans (by norm_num)) (by grind)

theorem hi_product_exact (k : ℕ) (hk : k ≤ 739) :
    RN ((k:ℝ)*(hiQ:ℝ)) = (k:ℝ)*(hiQ:ℝ) := by
  have h : |(k:Int)*2977044471| < (2:Int)^53 := by
    rw [abs_of_nonneg (by positivity)]
    have h' := high_product_significand k hk
    norm_num at h' ⊢
    grind
  have he := dyadic_exact64 ((k:Int)*2977044471) (-32) h (by norm_num)
  norm_num [hiQ,zpow_neg] at he ⊢
  rw [show (k:ℝ)*(2977044471/4294967296) = (k:ℝ)*2977044471*(1/4294967296) by ring]
  exact he

/-- A reusable absolute budget derived from FloatSpec, not postulated. -/
theorem round_abs (x M δ : ℝ) (hx : |x| ≤ M)
    (hu : unitRoundoff 53*M ≤ δ) (he : halfSubnormal 53 1024 ≤ δ) :
    |RN x-x| ≤ δ := by
  refine (round_error 53 1024 (by norm_num) x).trans ?_
  unfold budget
  apply max_le
  · exact (mul_le_mul_of_nonneg_left hx (by norm_num [unitRoundoff])).trans hu
  · exact he

theorem select_rounded (a : ℝ) (k : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 512)
    (hk : let b := RN (a*(log2eQ:ℝ)); let c := RN (b+1/2)
          (k:ℝ) ≤ c ∧ c < (k:ℝ)+1) :
    k ≤ 739 ∧ |(k:ℝ)*Real.log 2-a| ≤ 347/1000 := by
  let b := RN (a*(log2eQ:ℝ))
  let c := RN (b+1/2)
  have hb : |b-a*(log2eQ:ℝ)| ≤ 1/10^13 := by
    apply round_abs _ 739
    · rw [abs_of_nonneg (mul_nonneg ha (by norm_num [log2eQ]))]
      norm_num [log2eQ]
      linarith only [ha']
    · norm_num [unitRoundoff]
    · norm_num [halfSubnormal,zpow_neg]
  have hc : |c-(b+1/2)| ≤ 1/10^13 := by
    apply round_abs _ 740
    · have h := abs_le.mp hb
      norm_num [log2eQ] at h
      rw [abs_le]
      constructor <;> linarith only [h.1,h.2,ha,ha']
    · norm_num [unitRoundoff]
    · norm_num [halfSubnormal,zpow_neg]
  exact select_range a b c k ha ha' hb hc hk

/-- Full split reduction in the rounded model. The only remaining input
    from conversion is the integer truncation contract for k. -/
theorem rounded_reduction (a : ℝ) (k : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 512)
    (hk : let b := RN (a*(log2eQ:ℝ)); let c := RN (b+1/2)
          (k:ℝ) ≤ c ∧ c < (k:ℝ)+1) :
    let r := RN (RN (RN ((k:ℝ)*(hiQ:ℝ))-a)+RN ((k:ℝ)*(loQ:ℝ)))
    k ≤ 739 ∧ |r-((k:ℝ)*Real.log 2-a)| ≤ 3/10^16 ∧ |r| ≤ 35/100 := by
  dsimp only
  have hs := select_rounded a k ha ha' hk
  rw [hi_product_exact k hs.1]
  let d := RN ((k:ℝ)*(hiQ:ℝ)-a)
  let e := RN ((k:ℝ)*(loQ:ℝ))
  let r := RN (d+e)
  have hk' : (k:ℝ) ≤ 739 := by exact_mod_cast hs.1
  have hk0 : (0:ℝ) ≤ k := by positivity
  have hhi : |(hiQ:ℝ)-Real.log 2| ≤ 2/10^10 := by
    have h := abs_le.mp ln2_enclosure
    unfold ln2mid at h
    rw [abs_le]
    norm_num [hiQ]
    constructor <;> linarith only [h.1,h.2]
  have hdx : |(k:ℝ)*(hiQ:ℝ)-a| ≤ 348/1000 := by
    rw [show (k:ℝ)*(hiQ:ℝ)-a = ((k:ℝ)*Real.log 2-a)+(k:ℝ)*((hiQ:ℝ)-Real.log 2) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg hk0]
    calc
      _ ≤ 347/1000+739*(2/10^10) := add_le_add hs.2 (mul_le_mul hk' hhi (abs_nonneg _) (by norm_num))
      _ ≤ 348/1000 := by norm_num
  have hex : |(k:ℝ)*(loQ:ℝ)| ≤ 2/10^7 := by
    rw [abs_mul,abs_of_nonneg hk0]
    calc
      _ ≤ 739*|(loQ:ℝ)| := mul_le_mul_of_nonneg_right hk' (abs_nonneg _)
      _ ≤ _ := by norm_num [loQ]
  have hd : |d-((k:ℝ)*(hiQ:ℝ)-a)| ≤ 1/10^16 := by
    apply round_abs _ (348/1000) _ hdx <;> norm_num [unitRoundoff,halfSubnormal,zpow_neg]
  have he : |e-(k:ℝ)*(loQ:ℝ)| ≤ 1/10^22 := by
    apply round_abs _ (2/10^7) _ hex <;> norm_num [unitRoundoff,halfSubnormal,zpow_neg]
  have hsum : |d+e| ≤ 35/100 := by
    have hd' := abs_le.mp hd
    have he' := abs_le.mp he
    have hdx' := abs_le.mp hdx
    have hex' := abs_le.mp hex
    rw [abs_le]
    constructor <;> linarith only [hd'.1,hd'.2,he'.1,he'.2,hdx'.1,hdx'.2,hex'.1,hex'.2]
  have hr : |r-(d+e)| ≤ 1/10^16 := by
    apply round_abs _ (35/100) _ hsum <;> norm_num [unitRoundoff,halfSubnormal,zpow_neg]
  have h := split_reduction a d e r k hs.1 hd he hr
  refine ⟨hs.1,h,?_⟩
  have hh := abs_le.mp h
  have hx := abs_le.mp hs.2
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,hx.1,hx.2]

/-- Scaling exponent constructed by the SIMD packet remains normal. -/
theorem scale_exponent (k : ℕ) (hk : k ≤ 739) : 1 ≤ 1023-k ∧ 1023-k ≤ 2046 := by grind

end AxiomADResearch.FloatSpecRangePrecision
