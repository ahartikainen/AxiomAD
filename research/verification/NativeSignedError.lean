import NativeNearestError

namespace AxiomADResearch.NativeSignedError
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Aeneas Aeneas.Std Result native_guards NativeCertifiedWord NativeBinary64Dispatch NativeBinary64Rounding NativeBinary64OperationRounding NativeBinary64Arithmetic NativeBinary64Cells NativeNegateWord NativeNearestError

/-- Signed value in min-subnormal units. A finite word is a dyadic real;
    the sign of zero is separately covered by the bit-level certificate. -/
def signReal (s : Bool) (x : ℝ) : ℝ := if s then -x else x

def wordSign (w : Nat) : Bool := decide (sign ≤ w)

def scaledReal (w : Nat) : ℝ := signReal (wordSign w) (wordMagnitude w)

@[irreducible] noncomputable def unitScale : ℝ := 2^1074

theorem unitScale_eq : unitScale = (2:ℝ)^1074 := by unfold unitScale; rfl

noncomputable def wordReal (w : Nat) : ℝ := scaledReal w / unitScale

noncomputable def roundBudget (w : Nat) : ℝ := (2:ℝ)^indexPower (magnitudeIndex w) / 2 / unitScale

theorem unitScale_pos : 0 < unitScale := by unfold unitScale; positivity

theorem roundBudget_nonneg (w : Nat) : 0 ≤ roundBudget w := by unfold roundBudget unitScale; positivity

private theorem signReal_sub (s : Bool) (a b : ℝ) :
    |signReal s a - signReal s b| = |a-b| := by
  cases s
  · rfl
  · change |-a - -b| = |a-b|
    rw [show -a - -b = -(a-b) by ring,abs_neg]

private theorem signReal_mul (s t : Bool) (a b : ℝ) :
    signReal (s != t) (a*b) = signReal s a * signReal t b := by
  cases s <;> cases t <;> simp [signReal]

private theorem signReal_div (s t : Bool) (a b : ℝ) :
    signReal (s != t) (a/b) = signReal s a / signReal t b := by
  cases s <;> cases t <;> simp [signReal,neg_div,div_neg]

private theorem signReal_scale (s : Bool) (a b : ℝ) :
    signReal s (a/b) = signReal s a / b := by cases s <;> simp [signReal,neg_div]

theorem scaledReal_int (w : Nat) : scaledReal w = (wordScaled w : ℝ) := by
  unfold scaledReal wordSign wordMagnitude wordScaled signedCoeff signReal sign
  split <;> simp_all

private theorem parts_sign (w : Nat) (p : BinaryParts) (h : partsPost w (some p)) :
    p.negative = wordSign w := h.2.1

private theorem signReal_natAbs (s : Bool) (i : Int) (h : signedCoeff s i.natAbs = i) :
    signReal s (i.natAbs : ℝ) = (i : ℝ) := by
  have hh : ((signedCoeff s i.natAbs : Int) : ℝ) = (i : ℝ) := by rw [h]
  cases s <;> simpa [signReal,signedCoeff] using hh

theorem scaledReal_flipped (w : Nat) (hw : w < 18446744073709551616) :
    scaledReal (flipped w) = -scaledReal w := by
  have hm : wordMagnitude (flipped w) = wordMagnitude w := by
    unfold wordMagnitude magnitudeIndex
    rw [show flipped w % 9223372036854775808 = w % 9223372036854775808 from flipped_magnitude_word w hw]
  unfold scaledReal
  rw [hm]
  unfold wordSign flipped sign
  by_cases h : w < 9223372036854775808
  · have h' : 9223372036854775808 ≤ w + 9223372036854775808 := by omega
    simp [h,h',Nat.not_le.mpr h,signReal]
  · have h' : ¬ 9223372036854775808 ≤ w - 9223372036854775808 := by omega
    simp [h,h',Nat.le_of_not_gt h,signReal]

/-- Independent signed real arithmetic on the operand words, before rounding. -/
noncomputable def exactReal (op a b c : Nat) : ℝ :=
  match op with
  | 0 => -wordReal a
  | 1 => wordReal a * wordReal a
  | 2 => 1 / wordReal a
  | 3 => wordReal a + wordReal b
  | 4 => wordReal a - wordReal b
  | 5 => wordReal a * wordReal b
  | 6 => wordReal a / wordReal b
  | 7 => Real.sqrt (wordReal a)
  | 8 => wordReal a * wordReal b + wordReal c
  | _ => 0

private theorem wordReal_flipped (w : U64) : wordReal (flipped w.val) = -wordReal w.val := by
  unfold wordReal
  rw [scaledReal_flipped _ w.hBounds,neg_div]

private theorem target_neg (a b c out : U64) (x y : BinaryParts)
    (hx : partsPost a.val (some x)) (hy : partsPost out.val (some y))
    (he : out.val = flipped a.val) :
    signReal (wordSign out.val) (exactMagnitude 0 a.val b.val c.val) / unitScale =
      exactReal 0 a.val b.val c.val := by
  rw [he]
  simp only [exactMagnitude,exactReal,wordReal]
  rw [← neg_div,← scaledReal_flipped _ a.hBounds]
  have hm : wordMagnitude (flipped a.val) = wordMagnitude a.val := by
    unfold wordMagnitude magnitudeIndex
    rw [show flipped a.val % 9223372036854775808 = a.val % 9223372036854775808 from flipped_magnitude_word a.val a.hBounds]
  rw [scaledReal,hm]

private theorem target_square (a b c out : U64) (x y : BinaryParts)
    (hx : partsPost a.val (some x)) (hy : partsPost out.val (some y))
    (h : productSpec x x y) :
    signReal (wordSign out.val) (exactMagnitude 1 a.val b.val c.val) / unitScale =
      exactReal 1 a.val b.val c.val := by
  have sx := parts_sign _ _ hx
  have sy := parts_sign _ _ hy
  have hx' := parts_signed_scaled _ _ hx
  have ku : unitScale ≠ 0 := ne_of_gt unitScale_pos
  have hs : wordSign out.val = false := by rw [←sy,h.1]; simp
  simp only [exactMagnitude,exactReal,hs,signReal,wordReal,scaledReal,←unitScale_eq]
  cases wordSign a.val <;> simp [signReal] <;> field_simp [ku]

private theorem target_reciprocal (a b c out : U64) (x y : BinaryParts)
    (hx : partsPost a.val (some x)) (hy : partsPost out.val (some y))
    (h : quotientSpec oneParts x y) :
    signReal (wordSign out.val) (exactMagnitude 2 a.val b.val c.val) / unitScale =
      exactReal 2 a.val b.val c.val := by
  have sx := parts_sign _ _ hx
  have sy := parts_sign _ _ hy
  have hx' := parts_signed_scaled _ _ hx
  have ku : unitScale ≠ 0 := ne_of_gt unitScale_pos
  have hs : wordSign out.val = wordSign a.val := by rw [←sy,h.1,sx]; simp [oneParts]
  simp only [exactMagnitude,exactReal,hs,wordReal,scaledReal,←unitScale_eq]
  cases wordSign a.val <;> simp [signReal] <;> field_simp [ku]

private theorem target_add (a b c out : U64) (x y : BinaryParts)
    (hx : partsPost a.val (some x)) (hy : partsPost out.val (some y))
    (z : BinaryParts) (hz : partsPost b.val (some z)) (h : signedCell (signedScaled x+signedScaled z) (x.negative && z.negative) y 2 0) :
    signReal (wordSign out.val) (exactMagnitude 3 a.val b.val c.val) / unitScale =
      exactReal 3 a.val b.val c.val := by
  have sx := parts_sign _ _ hx
  have sy := parts_sign _ _ hy
  have hx' := parts_signed_scaled _ _ hx
  have ku : unitScale ≠ 0 := ne_of_gt unitScale_pos
  simp only [exactMagnitude,exactReal,wordReal]
  rw [←hx',←parts_signed_scaled _ _ hz,←sy,signReal_natAbs _ _ h.1]
  push_cast
  rw [hx',parts_signed_scaled _ _ hz,←scaledReal_int,←scaledReal_int,add_div]

private theorem target_sub (a b c out : U64) (x y : BinaryParts)
    (hx : partsPost a.val (some x)) (hy : partsPost out.val (some y))
    (z : BinaryParts) (hz : partsPost (flipped b.val) (some z)) (h : signedCell (signedScaled x+signedScaled z) (x.negative && z.negative) y 2 0) :
    signReal (wordSign out.val) (exactMagnitude 4 a.val b.val c.val) / unitScale =
      exactReal 4 a.val b.val c.val := by
  have sx := parts_sign _ _ hx
  have sy := parts_sign _ _ hy
  have hx' := parts_signed_scaled _ _ hx
  have ku : unitScale ≠ 0 := ne_of_gt unitScale_pos
  simp only [exactMagnitude,exactReal,wordReal]
  rw [←hx',←parts_signed_scaled _ _ hz,←sy,signReal_natAbs _ _ h.1]
  push_cast
  rw [hx',parts_signed_scaled _ _ hz,←scaledReal_int,←scaledReal_int,scaledReal_flipped _ b.hBounds]
  ring

private theorem target_mul (a b c out : U64) (x y : BinaryParts)
    (hx : partsPost a.val (some x)) (hy : partsPost out.val (some y))
    (z : BinaryParts) (hz : partsPost b.val (some z)) (h : productSpec x z y) :
    signReal (wordSign out.val) (exactMagnitude 5 a.val b.val c.val) / unitScale =
      exactReal 5 a.val b.val c.val := by
  have sx := parts_sign _ _ hx
  have sy := parts_sign _ _ hy
  have hx' := parts_signed_scaled _ _ hx
  have ku : unitScale ≠ 0 := ne_of_gt unitScale_pos
  have hs : wordSign out.val = (wordSign a.val != wordSign b.val) := by rw [←sy,h.1,sx,parts_sign _ _ hz]
  simp only [exactMagnitude,exactReal,hs,wordReal,scaledReal,←unitScale_eq]
  rw [signReal_scale,signReal_mul]
  field_simp [ku]

private theorem target_div (a b c out : U64) (x y : BinaryParts)
    (hx : partsPost a.val (some x)) (hy : partsPost out.val (some y))
    (z : BinaryParts) (hz : partsPost b.val (some z)) (h : quotientSpec x z y) :
    signReal (wordSign out.val) (exactMagnitude 6 a.val b.val c.val) / unitScale =
      exactReal 6 a.val b.val c.val := by
  have sx := parts_sign _ _ hx
  have sy := parts_sign _ _ hy
  have hx' := parts_signed_scaled _ _ hx
  have ku : unitScale ≠ 0 := ne_of_gt unitScale_pos
  have hs : wordSign out.val = (wordSign a.val != wordSign b.val) := by rw [←sy,h.1,sx,parts_sign _ _ hz]
  simp only [exactMagnitude,exactReal,hs,wordReal,scaledReal,←unitScale_eq]
  rw [show wordMagnitude a.val * unitScale / wordMagnitude b.val = (wordMagnitude a.val / wordMagnitude b.val) * unitScale by ring]
  cases wordSign a.val <;> cases wordSign b.val <;> simp [signReal] <;> field_simp [ku]

private theorem target_root (a b c out : U64) (x y : BinaryParts)
    (hx : partsPost a.val (some x)) (hy : partsPost out.val (some y))
    (h : squareRootSpec x y) :
    signReal (wordSign out.val) (exactMagnitude 7 a.val b.val c.val) / unitScale =
      exactReal 7 a.val b.val c.val := by
  have sx := parts_sign _ _ hx
  have sy := parts_sign _ _ hy
  have hx' := parts_signed_scaled _ _ hx
  have ku : unitScale ≠ 0 := ne_of_gt unitScale_pos
  simp only [exactMagnitude,exactReal,wordReal,scaledReal,←unitScale_eq]
  have hm : 0 ≤ wordMagnitude a.val := Nat.cast_nonneg _
  rcases h.1 with hpos | hz
  · have ha : wordSign a.val = false := sx.symm.trans hpos
    have ho : wordSign out.val = false := sy.symm.trans (h.2.1.symm.trans hpos)
    rw [ha,ho]
    simp only [signReal,Bool.false_eq_true,ite_false]
    rw [Real.sqrt_mul hm,Real.sqrt_div hm]
    have hne : Real.sqrt unitScale ≠ 0 := ne_of_gt (Real.sqrt_pos.2 unitScale_pos)
    field_simp [ku,hne]
    rw [Real.sq_sqrt (le_of_lt unitScale_pos)]
  · have ha : wordMagnitude a.val = 0 := by rw [←parts_real_magnitude _ _ hx]; simp [partMagnitude,hz]
    rw [ha]
    cases wordSign a.val <;> cases wordSign out.val <;> simp [signReal]

private theorem target_fma (a b c out : U64) (x y : BinaryParts)
    (hx : partsPost a.val (some x)) (hy : partsPost out.val (some y))
    (z v : BinaryParts) (hz : partsPost b.val (some z)) (hv : partsPost c.val (some v)) (h : signedCell (signedScaled x*signedScaled z+signedScaled v*(2^1074 : Int)) ((x.negative != z.negative) && v.negative) y 0 1072) :
    signReal (wordSign out.val) (exactMagnitude 8 a.val b.val c.val) / unitScale =
      exactReal 8 a.val b.val c.val := by
  have sx := parts_sign _ _ hx
  have sy := parts_sign _ _ hy
  have hx' := parts_signed_scaled _ _ hx
  have ku : unitScale ≠ 0 := ne_of_gt unitScale_pos
  simp only [exactMagnitude,exactReal,wordReal,←unitScale_eq]
  rw [←hx',←parts_signed_scaled _ _ hz,←parts_signed_scaled _ _ hv,←sy,signReal_scale,signReal_natAbs _ _ h.1]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,←unitScale_eq]
  rw [hx',parts_signed_scaled _ _ hz,parts_signed_scaled _ _ hv,←scaledReal_int,←scaledReal_int,←scaledReal_int]
  change (scaledReal a.val * scaledReal b.val + scaledReal c.val * unitScale) / unitScale / unitScale = _
  field_simp [ku]

/-- Convert the unsigned nearest-even target to the independent signed real
    operation using the accepted operation-specific sign certificate. -/
theorem signed_target (op : Nat) (a b c out : U64)
    (h : wordCertificate op a.val b.val c.val out.val) :
    signReal (wordSign out.val) (exactMagnitude op a.val b.val c.val) / unitScale =
      exactReal op a.val b.val c.val := by
  obtain ⟨x,y,hx,hy,h⟩ := h
  cases h with
  | neg he => exact target_neg a b c out x y hx hy he
  | square h => exact target_square a b c out x y hx hy h
  | reciprocal h => exact target_reciprocal a b c out x y hx hy h
  | add z hz h => exact target_add a b c out x y hx hy z hz h
  | sub z hz h => exact target_sub a b c out x y hx hy z hz h
  | mul z hz h => exact target_mul a b c out x y hx hy z hz h
  | div z hz h => exact target_div a b c out x y hx hy z hz h
  | root h => exact target_root a b c out x y hx hy h
  | fma z v hz hv h => exact target_fma a b c out x y hx hy z v hz hv h

/-- The signed local rounding bound, with sign chosen by the exact certificate,
    not by an assumption about the candidate provider. -/
theorem word_certificate_error (op : Nat) (a b c out : U64)
    (h : wordCertificate op a.val b.val c.val out.val) :
    |wordReal out.val - exactReal op a.val b.val c.val| ≤ roundBudget out.val := by
  rw [← signed_target op a b c out h]
  unfold wordReal scaledReal roundBudget
  rw [← sub_div,abs_div,abs_of_pos unitScale_pos,signReal_sub]
  apply div_le_div_of_nonneg_right _ unitScale_pos.le
  rw [abs_sub_comm]
  exact nearest_error _ _ (word_certificate_nearest op a b c out h)

universe u

/-- Actual extracted carrier: a successful output has a signed real error
    bound depending on its own word. Failed arithmetic returns absence. -/

theorem certified_step_signed_error {P : Type u} (inst : WordCandidate P)
    (emit : P → U8 → U64 → U64 → U64 → U64) (h : ProviderTotal inst emit)
    (provider : P) (op : U8) (a b c : Option U64) :
    certified_step inst provider op a b c ⦃ r => r.provider = provider ∧ ∀ w, r.word = some w →
      ∃ x y z, a = some x ∧ b = some y ∧ c = some z ∧
        wordCertificate op.val x.val y.val z.val w.val ∧
        |wordReal w.val - exactReal op.val x.val y.val z.val| ≤ roundBudget w.val ⦄ := by
  apply WP.spec_mono (certified_step_spec inst emit h provider op a b c)
  intro r hr
  refine ⟨hr.1,?_⟩
  intro w hw
  obtain ⟨x,y,z,hx,hy,hz,hc⟩ := hr.2 w hw
  exact ⟨x,y,z,hx,hy,hz,hc,word_certificate_error _ _ _ _ _ hc⟩

end AxiomADResearch.NativeSignedError
