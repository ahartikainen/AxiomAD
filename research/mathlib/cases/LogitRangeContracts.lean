import FloatFormatCertificate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AxiomADResearch.LogitRangeContracts
open FloatFormatCertificate Finset
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096

/-! Concrete coefficient and range selection contracts for the binary64
packet polynomial. Native coefficient word equality is checked separately
in Rust. The range theorem assumes the stated local arithmetic errors;
it does not assert universal Rust/ISA correspondence. -/

-- Only positive normal words occur in the coefficient tables. Compare
-- integers, so the kernel does not need to evaluate rational typeclasses.
def numerator (w : Nat) : Nat := (2^52 + w % 2^52) * 2^(w / 2^52)
def denominator : Nat := 2^1075

def coeffOK (w d : Nat) : Bool :=
  decide (0 < d ∧ 0 < w/2^52 ∧ w/2^52 ≤ 1075 ∧
    (2^53-1)*denominator ≤ d*numerator w*2^53 ∧
    d*numerator w*2^53 ≤ (2^53+1)*denominator)

theorem normal_decode (w : Nat) (he : 0 < w/2^52) (hle : w/2^52 ≤ 1075) :
    decodeWord .binary64 w = some ((numerator w : ℚ)/(denominator : ℚ)) := by
  have hw : w < 2^64 := by omega
  have hs : w < 2^63 := by omega
  have hdiv : w/2^52 < 2048 := by omega
  have hn : w/2^52 ≠ 0 := by omega
  have hf : w/2^52 ≠ 2047 := by omega
  norm_num at hw hs hdiv hn hf
  simp [decodeWord, decode, fromBits, magnitude, wordCount, signMask,
    exponentCount, fractionCount, exponentBits, fractionBits, bias,
    hw, not_le.mpr hs, Nat.mod_eq_of_lt hdiv, not_lt.mpr hn, hf, numerator, denominator, Nat.cast_mul, Nat.cast_pow]
  norm_num

theorem coeff_sound (w d : Nat) (h : coeffOK w d = true) :
    ∃ x : ℚ, decodeWord .binary64 w = some x ∧
      |(x:ℝ)-1/(d:ℝ)| ≤ 1/((d:ℝ)*2^53) := by
  simp only [coeffOK, decide_eq_true_eq] at h
  obtain ⟨hd,he,hle,hlo,hhi⟩ := h
  refine ⟨_,normal_decode w he hle,?_⟩
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hden : 0 < (denominator:ℝ) := by unfold denominator; positivity
  have hl : ((2^53-1:Nat):ℝ)*(denominator:ℝ) ≤ (d:ℝ)*(numerator w:ℝ)*2^53 := by exact_mod_cast hlo
  have hu : ((d:ℝ)*(numerator w:ℝ)*2^53) ≤ ((2^53+1:Nat):ℝ)*(denominator:ℝ) := by exact_mod_cast hhi
  norm_num at hl hu
  push_cast
  rw [abs_le]
  constructor <;> (field_simp; nlinarith only [hl,hu])

def expWords : List Nat := [4607182418800017408, 4607182418800017408, 4602678819172646912, 4595172819793696085, 4586165620538955093, 4575957461383581969, 4564047942368979991, 4551452160554016794, 4537941361671905306, 4523617214285662004, 4508805057796939612, 4493156764026750180, 4477122120089393304, 4460272573143870729]
def logWords : List Nat := [4607182418800017408, 4599676419421066581, 4596373779694328218, 4594314991293244562, 4592670820000712476, 4591215111030249286, 4590207312512236308, 4589468260265693457, 4588638185040256542, 4587745830934523688, 4587023449039406616, 4586426698778222948, 4585925428558828667, 4585498420594159464, 4585130310279789462, 4584809698070499460]

def expTable : List (Nat × Nat) := expWords.zip ((List.range 14).map Nat.factorial)
def logTable : List (Nat × Nat) := logWords.zip ((List.range 16).map fun i => 2*i+1)

theorem exp_coefficients : expTable.length = 14 ∧ expTable.all (fun (w,q) => coeffOK w q) = true := by decide

theorem log_coefficients : logTable.length = 16 ∧ logTable.all (fun (w,q) => coeffOK w q) = true := by decide

def hiWord : Nat := 4604418534311723008
def loWord : Nat := 4461442080421002358
def log2eWord : Nat := 4609176140021203710
def hiQ : ℚ := 2977044471 / 4294967296
def loQ : ℚ := 3691024475790907 / 19342813113834066795298816
def log2eQ : ℚ := 3248660424278399 / 2251799813685248

theorem range_constants_decoded :
    decodeWord .binary64 hiWord = some hiQ ∧ decodeWord .binary64 loWord = some loQ ∧
      decodeWord .binary64 log2eWord = some log2eQ := by
  constructor
  · rw [normal_decode hiWord (by decide) (by decide)]
    congr 1
    norm_num [hiWord, hiQ, numerator, denominator]
  · constructor
    · rw [normal_decode loWord (by decide) (by decide)]
      congr 1
      norm_num [loWord, loQ, numerator, denominator]
    · rw [normal_decode log2eWord (by decide) (by decide)]
      congr 1
      norm_num [log2eWord, log2eQ, numerator, denominator]

noncomputable def ln2mid : ℝ := 6931471805599453094172321215 / 10^28

/-- A rational enclosure of log 2, using its odd-power expansion at 1/3. -/
theorem ln2_enclosure : |Real.log 2 - ln2mid| ≤ 1 / 10^28 := by
  have h := Real.sum_range_sub_log_div_le (x := (1/3 : ℝ)) (by norm_num) 32
  norm_num [Finset.sum_range_succ] at h
  unfold ln2mid
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2]

theorem ln2_bounds : 0 < Real.log 2 ∧ Real.log 2 ≤ 693148/1000000 := by
  have h := abs_le.mp ln2_enclosure
  unfold ln2mid at h
  constructor <;> linarith only [h.1,h.2]

/-- The reciprocal constant's error is stated after multiplying by log 2,
    avoiding an additional division proof in range selection. -/
theorem reciprocal_constant : |(log2eQ:ℝ)*Real.log 2-1| ≤ 1/10^16 := by
  have h := abs_le.mp ln2_enclosure
  unfold ln2mid at h
  norm_num [log2eQ]
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

theorem split_constant : |(hiQ:ℝ)+(loQ:ℝ)-Real.log 2| ≤ 1/10^25 := by
  have h := abs_le.mp ln2_enclosure
  unfold ln2mid at h
  norm_num [hiQ,loQ]
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

/-- The high-part product uses fewer than 42 integer bits before scaling
    by 2^-32, so the exact dyadic product fits a binary64 significand. -/
theorem high_product_significand (k : ℕ) (hk : k ≤ 739) :
    k*2977044471 < 2^42 := by omega

/-- Correct range even if local rounding changes which adjacent exponent
    is selected at a half-integer boundary. -/
theorem select_range (a b c : ℝ) (k : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 512)
    (hb : |b-a*(log2eQ:ℝ)| ≤ 1/10^13) (hc : |c-(b+1/2)| ≤ 1/10^13)
    (hk : (k:ℝ) ≤ c ∧ c < (k:ℝ)+1) :
    k ≤ 739 ∧ |(k:ℝ)*Real.log 2-a| ≤ 347/1000 := by
  have h1 := abs_le.mp hb
  have h2 := abs_le.mp hc
  have hc' : c < 740 := by
    norm_num [log2eQ] at h1
    linarith only [ha',h1.2,h2.2]
  have hk' : (k:ℝ) < 740 := hk.1.trans_lt hc'
  have hkn : k < 740 := by exact_mod_cast hk'
  refine ⟨by omega,?_⟩
  have hn : |(k:ℝ)-a*(log2eQ:ℝ)| ≤ 1/2+2/10^13 := by
    rw [abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hk.1,hk.2]
  have hlog := ln2_bounds
  have he := reciprocal_constant
  rw [show (k:ℝ)*Real.log 2-a = ((k:ℝ)-a*(log2eQ:ℝ))*Real.log 2 + a*((log2eQ:ℝ)*Real.log 2-1) by ring]
  calc
    _ ≤ |((k:ℝ)-a*(log2eQ:ℝ))*Real.log 2|+|a*((log2eQ:ℝ)*Real.log 2-1)| := abs_add_le _ _
    _ ≤ (1/2+2/10^13)*(693148/1000000)+512*(1/10^16) := by
      rw [abs_mul,abs_mul,abs_of_pos hlog.1,abs_of_nonneg ha]
      gcongr
      exact hlog.2
    _ ≤ 347/1000 := by norm_num

/-- Compose split constant and local arithmetic errors. The exact high
    product and finite model error bounds are separate obligations. -/
theorem split_reduction (a d e r : ℝ) (k : ℕ) (hk : k ≤ 739)
    (hd : |d-((k:ℝ)*(hiQ:ℝ)-a)| ≤ 1/10^16)
    (he : |e-(k:ℝ)*(loQ:ℝ)| ≤ 1/10^22)
    (hr : |r-(d+e)| ≤ 1/10^16) :
    |r-((k:ℝ)*Real.log 2-a)| ≤ 3/10^16 := by
  have h1 := abs_le.mp hd
  have h2 := abs_le.mp he
  have h3 := abs_le.mp hr
  have h4 : |(k:ℝ)*((hiQ:ℝ)+(loQ:ℝ)-Real.log 2)| ≤ 739/10^25 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ))]
    have hkn : (k:ℝ) ≤ 739 := by exact_mod_cast hk
    calc
      _ ≤ 739*(1/10^25) := mul_le_mul hkn split_constant (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have h4' := abs_le.mp h4
  rw [abs_le]
  constructor <;> nlinarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4'.1,h4'.2]

end AxiomADResearch.LogitRangeContracts
