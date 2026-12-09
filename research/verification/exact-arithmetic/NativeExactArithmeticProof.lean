import ExactArithmetic
import NativeBinary64Rounding
import NativeBinary64Negation
import NativeBinary64Refinement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace AxiomADResearch.NativeExactArithmeticProof
open Aeneas Aeneas.Std Result ControlFlow native_guards exact_arithmetic
open NativeBinary64Scale NativeBinary64Cells NativeBinary64Arithmetic NativeBinary64Rounding
open NativeNegateWord NativeBinary64Negation NativeBinary64Refinement
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

def ratioTarget (n p : Nat) := n * 2^p
def ratioAt (d shift k : Nat) := indexMagnitude k * d * 2^shift

def ratioMatch (n p d shift k : Nat) : Prop :=
  k < infinityIndex ∧ ratioTarget n p = ratioAt d shift k

def RatioPost (n p d shift : Nat) (negative : Bool) (r : Option U64) : Prop :=
  match r with
  | none => ¬ ∃ k, ratioMatch n p d shift k
  | some w => ∃ k, ratioMatch n p d shift k ∧ w.val = (if negative then flipped k else k)

abbrev validRatio (d shift : Nat) : Prop := 0 < d ∧ d ≤ mantissaMax ∧ shift ≤ 2045

theorem ratioAt_strictMono (d shift : Nat) (hd : 0 < d) : StrictMono (ratioAt d shift) := by
  intro a b hab
  unfold ratioAt
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (index_strictMono hab) hd) (Nat.pow_pos (by decide))

theorem ratio_loop_spec (n : U128) (p : U32) (d : U128) (shift : U32) (negative : Bool)
    (hv : validRatio d.val shift.val) :
    exact_ratio_word_loop n p d shift negative 0#u64 9218868437227405312#u64
      ⦃ r => RatioPost n.val p.val d.val shift.val negative r ⦄ := by
  unfold exact_ratio_word_loop
  apply loop.spec_decr_nat (fun (t : U64 × U64) => t.2.val - t.1.val)
    (fun t => t.1.val ≤ t.2.val ∧ t.2.val ≤ infinityIndex ∧
      ∀ k, ratioMatch n.val p.val d.val shift.val k → t.1.val ≤ k ∧ k < t.2.val) _ _ _ ?_ ?_
  · rintro ⟨lo,hi⟩ ⟨hle,hhi,hkeep⟩
    dsimp only at hle hhi hkeep ⊢
    unfold exact_ratio_word_loop.body
    split
    next hlt =>
      have hlt' : lo.val < hi.val := hlt
      have hlim : hi.val ≤ 9218868437227405312 := hhi
      have hmax : U64.max = 18446744073709551615 := U64.max_eq
      apply WP.spec_bind (U64.add_spec (x:=lo) (y:=hi) (by rw [hmax]; omega))
      intro s hs
      step as ⟨mid,hm⟩
      have hm' : mid.val = (lo.val+hi.val)/2 := by scalar_tac
      have hml : lo.val ≤ mid.val := by omega
      have hmh : mid.val < hi.val := by omega
      have hmf : mid.val < infinityIndex := lt_of_lt_of_le hmh hhi
      have hms : mid.val < 9223372036854775808 := by unfold infinityIndex at hmf; omega
      have hmi : magnitudeIndex mid.val = mid.val := Nat.mod_eq_of_lt hms
      apply WP.spec_bind (binary_parts_spec mid)
      intro o ho
      cases o with
      | none =>
        simp only [partsPost] at ho
        unfold fractionUnit infinityIndex at *
        omega
      | some v =>
        have hvalid := partsPost_valid _ _ ho
        obtain ⟨hvc,hvp⟩ := parts_index _ _ ho
        rw [hmi] at hvc hvp
        obtain ⟨hd,hdb,hshift⟩ := hv
        obtain ⟨hmant,hpow,_⟩ := hvalid
        have hprod : v.coefficient.val * d.val ≤ U128.max := by
          rw [U128.max_eq]
          have h := Nat.mul_le_mul hmant hdb
          unfold mantissaMax at h
          omega
        dsimp only
        apply WP.spec_bind (U128.mul_spec (x:=v.coefficient) (y:=d) hprod)
        intro c hc
        apply WP.spec_bind (U32.add_spec (x:=v.power) (y:=shift) (by scalar_tac))
        intro q hq
        apply WP.spec_bind (compare_scaled_spec n p c q)
        intro cmp hcmp
        have hcomp : cmp.val = compareCode (ratioTarget n.val p.val) (ratioAt d.val shift.val mid.val) := by
          rw [hcmp,hc,hq,hvc,hvp]
          unfold ratioTarget ratioAt indexMagnitude
          rw [pow_add]
          congr 1
          ac_rfl
        split
        next he =>
          have hc1 : cmp.val = 1 := by simpa using congrArg (fun x : U8 => x.val) he
          have heq : ratioTarget n.val p.val = ratioAt d.val shift.val mid.val :=
            (compareCode_eq _ _).mp (hcomp.symm.trans hc1)
          split
          next hn =>
            apply WP.spec_bind (negate_word_spec mid)
            intro w hw
            simp only [WP.spec_ok,RatioPost]
            exact ⟨mid.val,⟨hmf,heq⟩,by simp [hn,hw]⟩
          next hn =>
            simp only [WP.spec_ok,RatioPost]
            exact ⟨mid.val,⟨hmf,heq⟩,by simp [hn]⟩
        next he =>
          have hc1 : cmp.val ≠ 1 := by intro hh; apply he; apply UScalar.eq_of_val_eq; simpa using hh
          split
          next hz =>
            have hc0 : cmp.val = 0 := by simpa using congrArg (fun x : U8 => x.val) hz
            have hless := (compareCode_lt _ _).mp (hcomp.symm.trans hc0)
            simp only [WP.spec_ok]
            refine ⟨hml,le_trans (le_of_lt hmh) hhi,?_,by omega⟩
            intro k hk
            refine ⟨(hkeep k hk).1,?_⟩
            by_contra hn
            have hle' : mid.val ≤ k := by omega
            have hge := (ratioAt_strictMono d.val shift.val hd).monotone hle'
            rw [← hk.2] at hge
            omega
          next hz =>
            have hc0 : cmp.val ≠ 0 := by intro hh; apply hz; apply UScalar.eq_of_val_eq; simpa using hh
            have hgreater : ratioAt d.val shift.val mid.val < ratioTarget n.val p.val := by
              have hne : ratioTarget n.val p.val ≠ ratioAt d.val shift.val mid.val := by
                intro hh; exact hc1 (hcomp.trans ((compareCode_eq _ _).mpr hh))
              have hnlt : ¬ ratioTarget n.val p.val < ratioAt d.val shift.val mid.val := by
                intro hh; exact hc0 (hcomp.trans ((compareCode_lt _ _).mpr hh))
              omega
            apply WP.spec_bind (U64.add_spec (x:=mid) (y:=1#u64) (by rw [hmax]; scalar_tac))
            intro next hnext
            simp only [WP.spec_ok]
            have hnext' : next.val = mid.val+1 := by scalar_tac
            refine ⟨by omega,hhi,?_,by omega⟩
            intro k hk
            refine ⟨?_,(hkeep k hk).2⟩
            by_contra hn
            have hle' : k ≤ mid.val := by omega
            have hge := (ratioAt_strictMono d.val shift.val hd).monotone hle'
            rw [← hk.2] at hge
            omega
    next hn =>
      have hn' : ¬ lo.val < hi.val := hn
      simp only [WP.spec_ok,RatioPost]
      rintro ⟨k,hk⟩
      have hh := hkeep k hk
      omega
  · change (0:Nat) ≤ 9218868437227405312 ∧ 9218868437227405312 ≤ infinityIndex ∧ _
    refine ⟨by decide,by rfl,?_⟩
    intro k hk
    exact ⟨Nat.zero_le _,hk.1⟩

theorem exact_ratio_word_spec (n : U128) (p : U32) (d : U128) (shift : U32) (negative : Bool) :
    exact_ratio_word n p d shift negative ⦃ r =>
      if validRatio d.val shift.val then RatioPost n.val p.val d.val shift.val negative r else r = none ⦄ := by
  classical
  unfold exact_ratio_word
  split
  next h =>
    have he : d.val = 0 := by simpa using congrArg (fun x : U128 => x.val) h
    simp [WP.spec_ok,validRatio,he]
  next h =>
    have hd : 0 < d.val := by
      by_contra hn
      apply h
      apply UScalar.eq_of_val_eq
      simp; omega
    split
    next h =>
      have h' : mantissaMax < d.val := h
      simp [WP.spec_ok,validRatio,show ¬ d.val ≤ mantissaMax by omega]
    next h =>
      have h' : ¬ mantissaMax < d.val := h
      split
      next h =>
        have hs : 2045 < shift.val := h
        simp [WP.spec_ok,validRatio,show ¬ shift.val ≤ 2045 by omega]
      next h =>
        have hs : ¬ 2045 < shift.val := h
        have hv : validRatio d.val shift.val := ⟨hd,by omega,by omega⟩
        apply WP.spec_mono (ratio_loop_spec n p d shift negative hv)
        intro r hr
        rw [ite_eq_left hv]
        exact hr


/-- Independent finite-word rational interpretation, using the established IEEE decoder. -/
def wordDecode (w : U64) : Option ℚ := Binary64Certificate.decode (fields w)
@[irreducible] def unit : ℚ := 2^1074

theorem unit_pos : 0 < unit := by unfold unit; positivity

def signedRat (negative : Bool) (x : ℚ) : ℚ := if negative then -x else x

theorem signedRat_mul (a b : Bool) (x y : ℚ) :
    signedRat (a != b) (x*y) = signedRat a x * signedRat b y := by
  cases a <;> cases b <;> simp [signedRat]

theorem signedRat_div (a b : Bool) (x y : ℚ) :
    signedRat (a != b) (x/y) = signedRat a x / signedRat b y := by
  cases a <;> cases b <;> simp [signedRat,neg_div,div_neg]

def magPart (v : BinaryParts) : ℚ := (v.coefficient.val : ℚ)*2^v.power.val

def partValue (v : BinaryParts) : ℚ := (signedScaled v : ℚ)/unit

theorem partValue_eq (v : BinaryParts) :
    partValue v = signedRat v.negative (magPart v / unit) := by
  unfold partValue signedScaled signedCoeff magPart signedRat
  cases v.negative <;> simp [neg_div]

theorem decode_parts (w : U64) (v : BinaryParts) (h : partsPost w.val (some v)) :
    wordDecode w = some (partValue v) := by
  simpa [wordDecode,fields,partValue,unit] using parts_decode w v h

def wordValue (w : U64) : ℚ :=
  signedRat (decide (sign ≤ w.val)) ((indexMagnitude (magnitudeIndex w.val) : ℚ)/unit)

theorem decode_wordValue (w : U64) (h : magnitudeIndex w.val < infinityIndex) :
    wordDecode w = some (wordValue w) := by
  have he : magnitudeIndex w.val / fractionUnit = w.val / fractionUnit % 2048 := by
    unfold magnitudeIndex fractionUnit; omega
  have hf : magnitudeIndex w.val % fractionUnit = w.val % fractionUnit := by
    unfold magnitudeIndex fractionUnit; omega
  have hfinite : w.val / 4503599627370496 % 2048 ≠ 2047 := by
    unfold magnitudeIndex infinityIndex fractionUnit at *; omega
  unfold wordDecode fields Binary64Certificate.decode Binary64Certificate.fromBits
  dsimp only
  simp only [hfinite, ite_false]
  congr 1
  unfold Binary64Certificate.magnitude wordValue signedRat indexMagnitude indexCoeff indexPower
  rw [he,hf]
  unfold fractionUnit sign unit
  have hh : (if w.val / 4503599627370496 % 2048 = 0 then
        (w.val % 4503599627370496 : Nat) / (2:ℚ)^1074
      else ((4503599627370496 + w.val % 4503599627370496 : Nat):ℚ) *
        2^(w.val / 4503599627370496 % 2048) / 2^1075) =
      (((if w.val / 4503599627370496 % 2048 = 0 then w.val % 4503599627370496
        else 4503599627370496 + w.val % 4503599627370496) *
        2^(w.val / 4503599627370496 % 2048-1) : Nat):ℚ) / 2^1074 := by
    by_cases hz : w.val / 4503599627370496 % 2048 = 0
    · simp [hz]
    · simp only [hz,ite_false,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      have hn : w.val / 4503599627370496 % 2048 = (w.val / 4503599627370496 % 2048 - 1) + 1 := by omega
      conv_lhs => rw [hn,pow_succ]
      rw [show (1075:Nat) = 1074+1 by decide,pow_succ]
      ring
  rw [hh]

theorem ratio_decode (n p d shift : Nat) (negative : Bool) (w : U64)
    (hv : validRatio d shift) (hr : RatioPost n p d shift negative (some w)) :
    wordDecode w = some (signedRat negative ((n:ℚ)*2^p / ((d:ℚ)*2^shift*unit))) := by
  obtain ⟨k,⟨hk,heq⟩,hw⟩ := hr
  have hks : k < sign := by unfold infinityIndex sign at *; omega
  have hm : magnitudeIndex w.val = k := by
    change w.val % sign = k
    cases negative with
    | false => rw [show w.val = k by simpa using hw]; exact Nat.mod_eq_of_lt hks
    | true =>
      rw [show w.val = k+sign by simpa [flipped,hks] using hw]
      unfold sign at hks ⊢
      omega
  have hs : decide (sign ≤ w.val) = negative := by
    cases negative <;> simp [hw,flipped,hks]
  rw [decode_wordValue w (by rw [hm]; exact hk),wordValue,hm,hs]
  congr 2
  have hcast : (n:ℚ)*2^p = (indexMagnitude k:ℚ)*d*2^shift := by
    unfold ratioTarget ratioAt at heq
    exact_mod_cast heq
  rw [hcast]
  have hd : (d:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hv.1)
  have hp : (2:ℚ)^shift ≠ 0 := by positivity
  field_simp [hd,hp,ne_of_gt unit_pos]

theorem ratio_decode_spec (n : U128) (p : U32) (d : U128) (shift : U32) (negative : Bool) :
    exact_ratio_word n p d shift negative ⦃ r =>
      ∀ w, r = some w → validRatio d.val shift.val ∧
        wordDecode w = some (signedRat negative ((n.val:ℚ)*2^p.val / ((d.val:ℚ)*2^shift.val*unit))) ⦄ := by
  apply WP.spec_mono (exact_ratio_word_spec n p d shift negative)
  intro r hr w hw
  subst r
  split at hr
  next h => exact ⟨h,ratio_decode _ _ _ _ _ _ h hr⟩
  next h => simp at hr

/-- A successful exact primitive computes its specified rational function, with
    both operands decoded and its real domain checked. Rejection is allowed. -/
def PrimitivePost (domain : ℚ → ℚ → Prop) (f : ℚ → ℚ → ℚ) (a b : U64) (r : Option U64) : Prop :=
  ∀ w, r = some w → ∃ x y : ℚ, wordDecode a = some x ∧ wordDecode b = some y ∧
      domain x y ∧ wordDecode w = some (f x y)

def everywhere (_ _ : ℚ) : Prop := True

theorem negate_decode (w : U64) : negate_word w ⦃ r => wordDecode r = (wordDecode w).map Neg.neg ⦄ := by
  exact NativeBinary64Negation.negate_word_decode w

theorem exact_add_spec (a b : U64) : exact_add_words a b ⦃ r => PrimitivePost everywhere (·+·) a b r ⦄ := by
  unfold exact_add_words
  apply WP.spec_bind (binary_parts_spec a)
  intro ox hx
  cases ox with
  | none => simp [PrimitivePost]
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro oy hy
    cases oy with
    | none => simp [PrimitivePost]
    | some y =>
      dsimp only
      apply WP.spec_bind (sum_binary_parts_spec x y)
      intro oz hz
      cases oz with
      | none => simp [PrimitivePost]
      | some z =>
        dsimp only
        apply WP.spec_mono (ratio_decode_spec z.coefficient z.power 1#u128 0#u32 z.negative)
        intro r hr w hw
        have he := (hr w hw).2
        refine ⟨partValue x,partValue y,decode_parts a x hx,decode_parts b y hy,trivial,?_⟩
        have hsum : signedScaled z = signedScaled x + signedScaled y := hz.1
        have hpart : partValue z = partValue x + partValue y := by
          unfold partValue
          rw [hsum,Int.cast_add,add_div]
        change wordDecode w = some (partValue x + partValue y)
        rw [← hpart,partValue_eq]
        simpa [magPart] using he


theorem exact_sub_spec (a b : U64) : exact_sub_words a b ⦃ r => PrimitivePost everywhere (·-·) a b r ⦄ := by
  unfold exact_sub_words
  apply WP.spec_bind (negate_decode b)
  intro nb hnb
  apply WP.spec_mono (exact_add_spec a nb)
  intro r hr w hw
  obtain ⟨x,y,hx,hy,unused1,hw'⟩ := hr w hw
  rw [hnb] at hy
  cases hb : wordDecode b with
  | none => simp [hb] at hy
  | some z =>
    simp [hb] at hy
    refine ⟨x,z,hx,rfl,trivial,?_⟩
    change wordDecode w = some (x-z)
    rw [hw',← hy,sub_eq_add_neg]

theorem exact_mul_spec (a b : U64) : exact_mul_words a b ⦃ r => PrimitivePost everywhere (·*·) a b r ⦄ := by
  unfold exact_mul_words
  apply WP.spec_bind (binary_parts_spec a)
  intro ox hx
  cases ox with
  | none => simp [PrimitivePost]
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro oy hy
    cases oy with
    | none => simp [PrimitivePost]
    | some y =>
      dsimp only
      have hxv := partsPost_valid _ _ hx
      have hyv := partsPost_valid _ _ hy
      have hp : x.coefficient.val * y.coefficient.val ≤ U128.max := by
        rw [U128.max_eq]
        have h := Nat.mul_le_mul hxv.1 hyv.1
        unfold mantissaMax at h
        omega
      apply WP.spec_bind (U128.mul_spec (x:=x.coefficient) (y:=y.coefficient) hp)
      intro c hc
      apply WP.spec_bind (U32.add_spec (x:=x.power) (y:=y.power) (by have := hxv.2.1; have := hyv.2.1; scalar_tac))
      intro p hp'
      apply WP.spec_mono (ratio_decode_spec c p 1#u128 1074#u32 (x.negative != y.negative))
      intro r hr w hw
      have he := (hr w hw).2
      refine ⟨partValue x,partValue y,decode_parts a x hx,decode_parts b y hy,trivial,?_⟩
      change wordDecode w = some (partValue x * partValue y)
      rw [he,partValue_eq,partValue_eq,←signedRat_mul]
      congr 2
      simp only [hc,hp',magPart,Nat.cast_mul,pow_add]
      change ((x.coefficient.val:ℚ)*y.coefficient.val * (2^x.power.val*2^y.power.val)) /
        ((1:ℚ)*2^1074*unit) = _
      rw [←show unit = (2:ℚ)^1074 by unfold unit; rfl]
      field_simp [ne_of_gt unit_pos]

theorem exact_div_spec (a b : U64) : exact_div_words a b ⦃ r => PrimitivePost (fun _ y => y ≠ 0) (·/·) a b r ⦄ := by
  unfold exact_div_words
  apply WP.spec_bind (binary_parts_spec a)
  intro ox hx
  cases ox with
  | none => simp [PrimitivePost]
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro oy hy
    cases oy with
    | none => simp [PrimitivePost]
    | some y =>
      dsimp only
      have hxv := partsPost_valid _ _ hx
      apply WP.spec_bind (U32.add_spec (x:=x.power) (y:=1074#u32) (by have := hxv.2.1; scalar_tac))
      intro p hp
      apply WP.spec_mono (ratio_decode_spec x.coefficient p y.coefficient y.power (x.negative != y.negative))
      intro r hr w hw
      obtain ⟨hvalid,he⟩ := hr w hw
      have hd : (y.coefficient.val:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hvalid.1
      have hmag : magPart y ≠ 0 := by unfold magPart; positivity
      refine ⟨partValue x,partValue y,decode_parts a x hx,decode_parts b y hy,?_,?_⟩
      · change partValue y ≠ 0
        rw [partValue_eq]
        unfold signedRat
        split <;> simp [hmag,ne_of_gt unit_pos]
      · change wordDecode w = some (partValue x / partValue y)
        rw [he,partValue_eq,partValue_eq,←signedRat_div]
        congr 2
        simp only [hp,magPart,pow_add]
        change (x.coefficient.val:ℚ)*(2^x.power.val*2^1074) /
          ((y.coefficient.val:ℚ)*2^y.power.val*unit) = _
        rw [←show unit = (2:ℚ)^1074 by unfold unit; rfl]
        have hpow : (2:ℚ)^y.power.val ≠ 0 := by positivity
        field_simp [hd,hpow,ne_of_gt unit_pos]


/-- The mathematical outputs in public coordinate order. -/
structure BinaryModel where
  value : ℚ
  tangent : ℚ
  gradient_a : ℚ
  gradient_b : ℚ
  hvp_a : ℚ
  hvp_b : ℚ

structure UnaryModel where
  value : ℚ
  tangent : ℚ
  gradient : ℚ
  hvp : ℚ

def addModel (x y dx dy : ℚ) : BinaryModel := ⟨x+y,dx+dy,1,1,0,0⟩
def subModel (x y dx dy : ℚ) : BinaryModel := ⟨x-y,dx-dy,1,-1,0,0⟩
def mulModel (x y dx dy : ℚ) : BinaryModel := ⟨x*y,dx*y+x*dy,y,x,dy,dx⟩
def divModel (x y dx dy : ℚ) : BinaryModel :=
  ⟨x/y, (1/y)*dx-(x/y^2)*dy,1/y,-x/y^2,-dy/y^2,-dx/y^2+2*x*dy/y^3⟩
def squareModel (x dx : ℚ) : UnaryModel := ⟨x*x,2*x*dx,2*x,2*dx⟩
def reciprocalModel (x dx : ℚ) : UnaryModel := ⟨1/x,-dx/x^2,-1/x^2,2*dx/x^3⟩

def BinaryResult (j : BinaryJet) (m : BinaryModel) : Prop :=
  wordDecode j.value = some m.value ∧ wordDecode j.tangent = some m.tangent ∧
  wordDecode j.gradient_a = some m.gradient_a ∧ wordDecode j.gradient_b = some m.gradient_b ∧
  wordDecode j.hvp_a = some m.hvp_a ∧ wordDecode j.hvp_b = some m.hvp_b

def UnaryResult (j : UnaryJet) (m : UnaryModel) : Prop :=
  wordDecode j.value = some m.value ∧ wordDecode j.tangent = some m.tangent ∧
  wordDecode j.gradient = some m.gradient ∧ wordDecode j.hvp = some m.hvp

def BinaryPost (domain : ℚ → ℚ → Prop) (model : ℚ → ℚ → ℚ → ℚ → BinaryModel)
    (a b da db : U64) (r : Option BinaryJet) : Prop :=
  ∀ j, r = some j → ∃ x y dx dy : ℚ,
    wordDecode a = some x ∧ wordDecode b = some y ∧
    wordDecode da = some dx ∧ wordDecode db = some dy ∧
    domain x y ∧ BinaryResult j (model x y dx dy)

def UnaryPost (domain : ℚ → Prop) (model : ℚ → ℚ → UnaryModel)
    (a da : U64) (r : Option UnaryJet) : Prop :=
  ∀ j, r = some j → ∃ x dx : ℚ,
    wordDecode a = some x ∧ wordDecode da = some dx ∧ domain x ∧
    UnaryResult j (model x dx)

theorem decode_one : wordDecode ONE = some 1 := by
  unfold ONE wordDecode
  rw [Binary64Certificate.positive_normal _ (by decide) (by decide) (by decide)]
  congr 1
  change (4503599627370496 + 0 : Nat) * (2 : ℚ)^1023 / 2^1075 = 1
  rw [show (1075:Nat) = 1023+52 by decide,pow_add]
  norm_num only [Nat.add_zero,Nat.cast_ofNat]

theorem decode_minus_one : wordDecode MINUS_ONE = some (-1) := by
  have h := flipped_decode ⟨4607182418800017408,by decide⟩
  unfold MINUS_ONE
  change wordDecode 13830554455654793216#u64 = (wordDecode 4607182418800017408#u64).map Neg.neg at h
  have hone : wordDecode 4607182418800017408#u64 = some 1 := by simpa [ONE] using decode_one
  rw [hone] at h
  exact h

theorem decode_two : wordDecode TWO = some 2 := by
  unfold TWO wordDecode
  rw [Binary64Certificate.positive_normal _ (by decide) (by decide) (by decide)]
  congr 1
  change (4503599627370496 + 0 : Nat) * (2 : ℚ)^1024 / 2^1075 = 2
  rw [show (1024:Nat) = 1023+1 by decide,show (1075:Nat) = 1023+52 by decide,pow_add,pow_add]
  norm_num only [Nat.add_zero,Nat.cast_ofNat,pow_one]

theorem decode_zero : wordDecode 0#u64 = some 0 := Binary64Certificate.signed_zero _ (by decide) (by decide)

/-- Relational composition for exact primitives, not an assumption about
    a candidate provider. The decoded input values are unique. -/
theorem known_primitive {domain : ℚ → ℚ → Prop} {f : ℚ → ℚ → ℚ} {a b : U64}
    {m : Result (Option U64)} {x y : ℚ}
    (h : m ⦃ r => PrimitivePost domain f a b r ⦄)
    (hx : wordDecode a = some x) (hy : wordDecode b = some y) :
    m ⦃ r => ∀ w, r = some w → domain x y ∧ wordDecode w = some (f x y) ⦄ := by
  apply WP.spec_mono h
  intro r hr w hw
  obtain ⟨x',y',hx',hy',hd,ho⟩ := hr w hw
  rw [hx] at hx'
  rw [hy] at hy'
  cases Option.some.inj hx'
  cases Option.some.inj hy'
  exact ⟨hd,ho⟩

theorem exact_add_jet_spec (a b da db : U64) :
    exact_add_jet a b da db ⦃ r => BinaryPost everywhere addModel a b da db r ⦄ := by
  unfold exact_add_jet
  apply WP.spec_bind (exact_add_spec a b)
  intro o1 ho1
  cases o1
  · simp [BinaryPost,UnaryPost]
  rename_i v
  obtain ⟨x,y,hx,hy,hd,hv⟩ := ho1 v rfl
  dsimp only
  apply WP.spec_bind (exact_add_spec da db)
  intro o2 ho2
  cases o2
  · simp [BinaryPost,UnaryPost]
  rename_i t
  obtain ⟨dx,dy,hdx,hdy,unused2,ht⟩ := ho2 t rfl
  dsimp only
  simp only [WP.spec_ok,BinaryPost,Option.some.injEq,forall_eq']
  exact ⟨x,y,dx,dy,hx,hy,hdx,hdy,hd,by simp [BinaryResult,addModel,hv,ht,decode_one,decode_zero]⟩

theorem exact_sub_jet_spec (a b da db : U64) :
    exact_sub_jet a b da db ⦃ r => BinaryPost everywhere subModel a b da db r ⦄ := by
  unfold exact_sub_jet
  apply WP.spec_bind (exact_sub_spec a b)
  intro o3 ho3
  cases o3
  · simp [BinaryPost,UnaryPost]
  rename_i v
  obtain ⟨x,y,hx,hy,hd,hv⟩ := ho3 v rfl
  dsimp only
  apply WP.spec_bind (exact_sub_spec da db)
  intro o4 ho4
  cases o4
  · simp [BinaryPost,UnaryPost]
  rename_i t
  obtain ⟨dx,dy,hdx,hdy,unused3,ht⟩ := ho4 t rfl
  dsimp only
  simp only [WP.spec_ok,BinaryPost,Option.some.injEq,forall_eq']
  exact ⟨x,y,dx,dy,hx,hy,hdx,hdy,hd,by simp [BinaryResult,subModel,hv,ht,decode_one,decode_minus_one,decode_zero]⟩

theorem exact_mul_jet_spec (a b da db : U64) :
    exact_mul_jet a b da db ⦃ r => BinaryPost everywhere mulModel a b da db r ⦄ := by
  unfold exact_mul_jet
  apply WP.spec_bind (exact_mul_spec a b)
  intro o5 ho5
  cases o5
  · simp [BinaryPost,UnaryPost]
  rename_i v
  obtain ⟨x,y,hx,hy,hd,hv⟩ := ho5 v rfl
  dsimp only
  apply WP.spec_bind (exact_mul_spec da b)
  intro o6 ho6
  cases o6
  · simp [BinaryPost,UnaryPost]
  rename_i u
  obtain ⟨dx,y',hdx,hy',unused4,hu⟩ := ho6 u rfl
  dsimp only
  have he : y' = y := Option.some.inj (hy'.symm.trans hy)
  subst y'
  apply WP.spec_bind (exact_mul_spec a db)
  intro o7 ho7
  cases o7
  · simp [BinaryPost,UnaryPost]
  rename_i w
  obtain ⟨x',dy,hx',hdy,unused5,hw⟩ := ho7 w rfl
  dsimp only
  have he : x' = x := Option.some.inj (hx'.symm.trans hx)
  subst x'
  apply WP.spec_bind (known_primitive (exact_add_spec u w) hu hw)
  intro o8 ho8
  cases o8
  · simp [BinaryPost,UnaryPost]
  rename_i t
  obtain ⟨unused6,ht⟩ := ho8 t rfl
  dsimp only
  simp only [WP.spec_ok,BinaryPost,Option.some.injEq,forall_eq']
  exact ⟨x,y,dx,dy,hx,hy,hdx,hdy,hd,by simp [BinaryResult,mulModel,hv,ht,hx,hy,hdx,hdy]⟩

theorem exact_square_jet_spec (a da : U64) :
    exact_square_jet a da ⦃ r => UnaryPost (fun _ => True) squareModel a da r ⦄ := by
  unfold exact_square_jet
  apply WP.spec_bind (exact_mul_spec a a)
  intro o9 ho9
  cases o9
  · simp [BinaryPost,UnaryPost]
  rename_i v
  obtain ⟨x,y,hx,hy,unused7,hv⟩ := ho9 v rfl
  dsimp only
  have he : y = x := Option.some.inj (hy.symm.trans hx)
  subst y
  apply WP.spec_bind (known_primitive (exact_mul_spec TWO a) decode_two hx)
  intro o10 ho10
  cases o10
  · simp [BinaryPost,UnaryPost]
  rename_i g
  obtain ⟨unused8,hg⟩ := ho10 g rfl
  dsimp only
  apply WP.spec_bind (exact_mul_spec g da)
  intro o11 ho11
  cases o11
  · simp [BinaryPost,UnaryPost]
  rename_i t
  obtain ⟨g',dx,hg',hdx,unused9,ht⟩ := ho11 t rfl
  dsimp only
  have he : g' = 2*x := Option.some.inj (hg'.symm.trans hg)
  subst g'
  apply WP.spec_bind (known_primitive (exact_mul_spec TWO da) decode_two hdx)
  intro o12 ho12
  cases o12
  · simp [BinaryPost,UnaryPost]
  rename_i h
  obtain ⟨unused10,hh⟩ := ho12 h rfl
  dsimp only
  simp only [WP.spec_ok,UnaryPost,Option.some.injEq,forall_eq']
  exact ⟨x,dx,hx,hdx,trivial,by simp [UnaryResult,squareModel,hv,hg,ht,hh]⟩


theorem exact_reciprocal_jet_spec (a da : U64) :
    exact_reciprocal_jet a da ⦃ r => UnaryPost (fun x => x ≠ 0) reciprocalModel a da r ⦄ := by
  unfold exact_reciprocal_jet
  apply WP.spec_bind (exact_div_spec ONE a)
  intro oR1 hoR1
  cases oR1
  · simp [BinaryPost,UnaryPost]
  rename_i v
  obtain ⟨one,x,hone,hx,hd,hv⟩ := hoR1 v rfl
  dsimp only
  have he : one = 1 := Option.some.inj (hone.symm.trans decode_one)
  subst one
  change x ≠ 0 at hd
  change wordDecode v = some (1/x) at hv
  apply WP.spec_bind (known_primitive (exact_mul_spec v v) hv hv)
  intro oR2 hoR2
  cases oR2
  · simp [BinaryPost,UnaryPost]
  rename_i sq
  obtain ⟨unusedR1,hsq⟩ := hoR2 sq rfl
  dsimp only
  apply WP.spec_bind (negate_decode sq)
  intro g hg
  rw [hsq] at hg
  change wordDecode g = some (-(1/x*(1/x))) at hg
  apply WP.spec_bind (exact_mul_spec g da)
  intro oR3 hoR3
  cases oR3
  · simp [BinaryPost,UnaryPost]
  rename_i t
  obtain ⟨g',dx,hg',hdx,unusedR2,ht⟩ := hoR3 t rfl
  dsimp only
  have he : g' = -(1/x*(1/x)) := Option.some.inj (hg'.symm.trans hg)
  subst g'
  apply WP.spec_bind (known_primitive (exact_mul_spec TWO sq) decode_two hsq)
  intro oR4 hoR4
  cases oR4
  · simp [BinaryPost,UnaryPost]
  rename_i tw
  obtain ⟨unusedR3,htw⟩ := hoR4 tw rfl
  dsimp only
  apply WP.spec_bind (known_primitive (exact_mul_spec tw v) htw hv)
  intro oR5 hoR5
  cases oR5
  · simp [BinaryPost,UnaryPost]
  rename_i curv
  obtain ⟨unusedR4,hcurv⟩ := hoR5 curv rfl
  dsimp only
  apply WP.spec_bind (known_primitive (exact_mul_spec curv da) hcurv hdx)
  intro oR6 hoR6
  cases oR6
  · simp [BinaryPost,UnaryPost]
  rename_i h
  obtain ⟨unusedR5,hh⟩ := hoR6 h rfl
  dsimp only
  simp only [WP.spec_ok,UnaryPost,Option.some.injEq,forall_eq']
  refine ⟨x,dx,hx,hdx,hd,?_⟩
  simp [UnaryResult,reciprocalModel,hv,ht,hg,hh]
  repeat' apply And.intro
  all_goals field_simp [hd]

theorem exact_div_jet_spec (a b da db : U64) :
    exact_div_jet a b da db ⦃ r => BinaryPost (fun _ y => y ≠ 0) divModel a b da db r ⦄ := by
  unfold exact_div_jet
  apply WP.spec_bind (exact_div_spec a b)
  intro oR7 hoR7
  cases oR7
  · simp [BinaryPost,UnaryPost]
  rename_i v
  obtain ⟨x,y,hx,hy,hd,hv⟩ := hoR7 v rfl
  dsimp only
  change y ≠ 0 at hd
  change wordDecode v = some (x/y) at hv
  apply WP.spec_bind (known_primitive (exact_div_spec ONE b) decode_one hy)
  intro oR8 hoR8
  cases oR8
  · simp [BinaryPost,UnaryPost]
  rename_i inv
  obtain ⟨unusedD1,hi⟩ := hoR8 inv rfl
  dsimp only
  change wordDecode inv = some (1/y) at hi
  apply WP.spec_bind (known_primitive (exact_mul_spec v inv) hv hi)
  intro oR9 hoR9
  cases oR9
  · simp [BinaryPost,UnaryPost]
  rename_i prod
  obtain ⟨unusedD2,hprod⟩ := hoR9 prod rfl
  dsimp only
  apply WP.spec_bind (negate_decode prod)
  intro gb hgb
  rw [hprod] at hgb
  change wordDecode gb = some (-(x/y*(1/y))) at hgb
  apply WP.spec_bind (known_primitive (exact_mul_spec inv inv) hi hi)
  intro oR10 hoR10
  cases oR10
  · simp [BinaryPost,UnaryPost]
  rename_i sq
  obtain ⟨unusedD3,hsq⟩ := hoR10 sq rfl
  dsimp only
  apply WP.spec_bind (negate_decode sq)
  intro cross hcross
  rw [hsq] at hcross
  change wordDecode cross = some (-(1/y*(1/y))) at hcross
  apply WP.spec_bind (exact_mul_spec inv da)
  intro oR11 hoR11
  cases oR11
  · simp [BinaryPost,UnaryPost]
  rename_i u
  obtain ⟨i',dx,hi',hdx,unusedD4,hu⟩ := hoR11 u rfl
  dsimp only
  have he : i' = 1/y := Option.some.inj (hi'.symm.trans hi)
  subst i'
  apply WP.spec_bind (exact_mul_spec gb db)
  intro oR12 hoR12
  cases oR12
  · simp [BinaryPost,UnaryPost]
  rename_i w
  obtain ⟨g',dy,hg',hdy,unusedD5,hw⟩ := hoR12 w rfl
  dsimp only
  have he : g' = -(x/y*(1/y)) := Option.some.inj (hg'.symm.trans hgb)
  subst g'
  apply WP.spec_bind (known_primitive (exact_add_spec u w) hu hw)
  intro oR13 hoR13
  cases oR13
  · simp [BinaryPost,UnaryPost]
  rename_i t
  obtain ⟨unusedD6,ht⟩ := hoR13 t rfl
  dsimp only
  apply WP.spec_bind (known_primitive (exact_mul_spec cross db) hcross hdy)
  intro oR14 hoR14
  cases oR14
  · simp [BinaryPost,UnaryPost]
  rename_i ha
  obtain ⟨unusedD7,hha⟩ := hoR14 ha rfl
  dsimp only
  apply WP.spec_bind (known_primitive (exact_mul_spec TWO v) decode_two hv)
  intro oR15 hoR15
  cases oR15
  · simp [BinaryPost,UnaryPost]
  rename_i tw
  obtain ⟨unusedD8,htw⟩ := hoR15 tw rfl
  dsimp only
  apply WP.spec_bind (known_primitive (exact_mul_spec tw inv) htw hi)
  intro oR16 hoR16
  cases oR16
  · simp [BinaryPost,UnaryPost]
  rename_i temp
  obtain ⟨unusedD9,htemp⟩ := hoR16 temp rfl
  dsimp only
  apply WP.spec_bind (known_primitive (exact_mul_spec temp inv) htemp hi)
  intro oR17 hoR17
  cases oR17
  · simp [BinaryPost,UnaryPost]
  rename_i curv
  obtain ⟨unusedD10,hcurv⟩ := hoR17 curv rfl
  dsimp only
  apply WP.spec_bind (known_primitive (exact_mul_spec cross da) hcross hdx)
  intro oR18 hoR18
  cases oR18
  · simp [BinaryPost,UnaryPost]
  rename_i h
  obtain ⟨unusedD11,hh⟩ := hoR18 h rfl
  dsimp only
  apply WP.spec_bind (known_primitive (exact_mul_spec curv db) hcurv hdy)
  intro oR19 hoR19
  cases oR19
  · simp [BinaryPost,UnaryPost]
  rename_i k
  obtain ⟨unusedD12,hk⟩ := hoR19 k rfl
  dsimp only
  apply WP.spec_bind (known_primitive (exact_add_spec h k) hh hk)
  intro oR20 hoR20
  cases oR20
  · simp [BinaryPost,UnaryPost]
  rename_i hb
  obtain ⟨unusedD13,hhb⟩ := hoR20 hb rfl
  dsimp only
  simp only [WP.spec_ok,BinaryPost,Option.some.injEq,forall_eq']
  refine ⟨x,y,dx,dy,hx,hy,hdx,hdy,hd,?_⟩
  simp [BinaryResult,divModel,hv,ht,hi,hgb,hha,hhb]
  repeat' apply And.intro
  all_goals field_simp [hd]
  rw [sub_eq_add_neg]

end AxiomADResearch.NativeExactArithmeticProof
