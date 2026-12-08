import NativeBinary64Rounding

namespace AxiomADResearch.NativeBinary64OperationRounding
open Aeneas Aeneas.Std Result native_guards NativeBinary64Cells NativeBinary64Arithmetic
  NativeBinary64Dispatch NativeBinary64Rounding NativeNegateWord

/-- Exact signed value of a finite word, in units of the smallest subnormal. -/
def wordScaled (w : Nat) : Int := signedCoeff (decide (9223372036854775808 ≤ w)) (indexMagnitude (magnitudeIndex w))

def wordMagnitude (w : Nat) : ℝ := indexMagnitude (magnitudeIndex w)

def partMagnitude (v : BinaryParts) : ℝ := (v.coefficient.val : ℝ)*2^v.power.val

theorem parts_signed_scaled (w : Nat) (v : BinaryParts) (h : partsPost w (some v)) :
    signedScaled v = wordScaled w := by
  obtain ⟨hc,hp⟩ := parts_index w v h
  unfold signedScaled wordScaled indexMagnitude
  rw [h.2.1,hc,hp]

theorem parts_real_magnitude (w : Nat) (v : BinaryParts) (h : partsPost w (some v)) :
    partMagnitude v = wordMagnitude w := by
  obtain ⟨hc,hp⟩ := parts_index w v h
  simp [partMagnitude,wordMagnitude,indexMagnitude,hc,hp]

/-- Independent exact target magnitude in the common min-subnormal unit.
    Sign and invalid-domain rejection are carried by wordCertificate. -/
noncomputable def exactMagnitude (op a b c : Nat) : ℝ :=
  match op with
  | 0 => wordMagnitude a
  | 1 => wordMagnitude a * wordMagnitude a / 2^1074
  | 2 => 2^1074 * 2^1074 / wordMagnitude a
  | 3 => (wordScaled a + wordScaled b).natAbs
  | 4 => (wordScaled a + wordScaled (flipped b)).natAbs
  | 5 => wordMagnitude a * wordMagnitude b / 2^1074
  | 6 => wordMagnitude a * 2^1074 / wordMagnitude b
  | 7 => Real.sqrt (wordMagnitude a * 2^1074)
  | 8 => ((wordScaled a * wordScaled b + wordScaled c * (2^1074 : Int)).natAbs : ℝ) / 2^1074
  | _ => 0

set_option exponentiation.threshold 4096 in
private theorem pow1074 : (2:ℝ)^1074 = (2:ℝ)^1072 * 4 := by
  rw [show (1074:Nat)=1072+2 by decide,pow_add]
  norm_num only [show (2:ℝ)^2=4 by norm_num]

private theorem pow1076 : (2:ℝ)^1076 = (2:ℝ)^1074 * 4 := by
  rw [show (1076:Nat)=1074+2 by decide,pow_add]
  norm_num only [show (2:ℝ)^2=4 by norm_num]

set_option exponentiation.threshold 4096 in
theorem product_real_cell (x z y : BinaryParts) (h : productSpec x z y) :
    midpointCell y (partMagnitude x * partMagnitude z / 2^1074) := by
  have hr := ratio_real_cell _ _ _ _ y h.2
  simp only [Nat.cast_mul,Nat.cast_one,one_mul,pow_add] at hr
  unfold partMagnitude
  rw [pow1074]
  convert hr using 1
  ring

theorem quotient_real_cell (x z y : BinaryParts) (h : quotientSpec x z y) :
    midpointCell y (partMagnitude x * 2^1074 / partMagnitude z) := by
  have hr := ratio_real_cell _ _ _ _ y h.2
  simp only [pow_add] at hr
  unfold partMagnitude
  rw [pow1076] at hr
  have hz : (4:ℝ) ≠ 0 := by norm_num
  convert hr using 1
  field_simp [hz]

theorem root_magnitude_cell (x y : BinaryParts) (h : squareRootSpec x y) :
    midpointCell y (Real.sqrt (partMagnitude x * 2^1074)) := by
  have hr := root_real_cell _ _ y h.2.2
  simp only [pow_add] at hr
  have hp : (2:ℝ)^1078 = (2:ℝ)^1074 * 16 := by
    rw [show (1078:Nat)=1074+4 by decide,pow_add]
    norm_num only [show (2:ℝ)^4=16 by norm_num]
  rw [hp,← mul_assoc,← mul_assoc,Real.sqrt_mul (by positivity),show Real.sqrt (16:ℝ)=4 by
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 16 by norm_num)
    have hn := Real.sqrt_nonneg (16:ℝ)
    nlinarith] at hr
  simpa [partMagnitude] using hr

theorem sum_magnitude_cell (x z y : BinaryParts)
    (h : signedCell (signedScaled x+signedScaled z) (x.negative && z.negative) y 2 0) :
    midpointCell y ((signedScaled x+signedScaled z).natAbs : ℝ) := by
  have hr := signed_real_cell _ _ y _ _ h
  convert hr using 1
  norm_num

theorem fused_magnitude_cell (x z v y : BinaryParts)
    (h : signedCell (signedScaled x*signedScaled z+signedScaled v*(2^1074 : Int))
       ((x.negative != z.negative) && v.negative) y 0 1072) :
    midpointCell y (((signedScaled x*signedScaled z+signedScaled v*(2^1074 : Int)).natAbs : ℝ) / 2^1074) := by
  have hr := signed_real_cell _ _ y _ _ h
  simpa only [pow_zero,mul_one,pow1074] using hr

set_option exponentiation.threshold 4096 in
private theorem oneMagnitude : partMagnitude oneParts = (2:ℝ)^1074 := by
  unfold partMagnitude oneParts
  rw [show (1074:Nat)=52+1022 by decide,pow_add]
  congr 1
  norm_num

private theorem exact_index_nearest (w : Nat) (hw : w < infinityIndex) :
    nearestEven (indexMagnitude w : ℝ) w := by
  refine ⟨Nat.cast_nonneg _,hw,?_⟩
  intro j hj
  simp only [sub_self,abs_zero]
  refine ⟨abs_nonneg _,?_⟩
  intro hne _
  apply abs_pos.mpr
  intro he
  have he' : indexMagnitude w = indexMagnitude j := by exact_mod_cast sub_eq_zero.mp he
  exact hne (index_strictMono.injective he').symm

/-- Acceptance implies global nearest-even rounding of the exact result, with
    the separately proved wordCertificate retaining sign and domain guarantees. -/
theorem word_certificate_nearest (op : Nat) (a b c out : U64)
    (h : wordCertificate op a.val b.val c.val out.val) :
    nearestEven (exactMagnitude op a.val b.val c.val) (magnitudeIndex out.val) := by
  obtain ⟨x,y,hx,hy,h⟩ := h
  have hx' := parts_real_magnitude _ _ hx
  cases h with
  | neg he =>
    unfold exactMagnitude wordMagnitude
    have he' : magnitudeIndex out.val = magnitudeIndex a.val := by
      rw [he]
      exact flipped_magnitude_word a.val (by scalar_tac)
    rw [he']
    exact exact_index_nearest _ (parts_index_finite _ _ hx)
  | square h =>
    apply cell_nearest out y _ hy
    simpa only [exactMagnitude,←hx'] using product_real_cell x x y h
  | reciprocal h =>
    apply cell_nearest out y _ hy
    simpa only [exactMagnitude,←hx',oneMagnitude] using quotient_real_cell oneParts x y h
  | add z hz h =>
    apply cell_nearest out y _ hy
    simpa only [exactMagnitude,parts_signed_scaled _ _ hx,parts_signed_scaled _ _ hz] using sum_magnitude_cell x z y h
  | sub z hz h =>
    apply cell_nearest out y _ hy
    simpa only [exactMagnitude,parts_signed_scaled _ _ hx,parts_signed_scaled _ _ hz] using sum_magnitude_cell x z y h
  | mul z hz h =>
    apply cell_nearest out y _ hy
    simpa only [exactMagnitude,←hx',←parts_real_magnitude _ _ hz] using product_real_cell x z y h
  | div z hz h =>
    apply cell_nearest out y _ hy
    simpa only [exactMagnitude,←hx',←parts_real_magnitude _ _ hz] using quotient_real_cell x z y h
  | root h =>
    apply cell_nearest out y _ hy
    simpa only [exactMagnitude,←hx'] using root_magnitude_cell x y h
  | fma z v hz hv h =>
    apply cell_nearest out y _ hy
    simpa only [exactMagnitude,parts_signed_scaled _ _ hx,parts_signed_scaled _ _ hz,parts_signed_scaled _ _ hv]
      using fused_magnitude_cell x z v y h

theorem certify_scalar_word_nearest (op : U8) (a b c out : U64) :
    certify_scalar_word op a b c out ⦃ r => r = true →
      wordCertificate op.val a.val b.val c.val out.val ∧
      nearestEven (exactMagnitude op.val a.val b.val c.val) (magnitudeIndex out.val) ⦄ := by
  apply WP.spec_mono (certify_scalar_word_spec op a b c out)
  intro r h ht
  exact ⟨h ht,word_certificate_nearest _ _ _ _ _ (h ht)⟩

end AxiomADResearch.NativeBinary64OperationRounding
