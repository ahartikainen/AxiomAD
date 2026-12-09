import WideRoundedArithmetic
import NativeRoundedArithmeticProof

namespace AxiomADResearch.NativeWideRoundedProof
open Aeneas Aeneas.Std Result ControlFlow native_guards wide_rounded_arithmetic
open NativeBinary64Scale NativeBinary64Cells NativeBinary64Arithmetic NativeBinary64Rounding NativeNegateWord NativeRoundedArithmeticProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 4096

abbrev mag (a : U128) (p : U32) : Nat := a.val*2^p.val
abbrev small (a : U128) : Prop := a.val ≤ 2^110

def diffPost (a c : Nat) (o : Option (U128 × U32)) : Prop :=
  match o with
  | none => False
  | some (d,s) => mag d s + a = c

theorem close_difference_spec (a : U128) (p : U32) (c : U128) (r : U32)
    (ha : small a) (_hc : small c) (hle : mag a p ≤ mag c r) (hnear : mag c r ≤ 2*mag a p) :
    close_difference a p c r ⦃ o => diffPost (mag a p) (mag c r) o ⦄ := by
  unfold close_difference
  split
  next h =>
    have hp : r.val ≤ p.val := h
    apply WP.spec_bind (U32.sub_spec hp)
    intro d hd
    have he : mag a p = (a.val*2^d.val)*2^r.val := by rw [hd.1]; exact scale_factor _ _ _ hp
    have hal : a.val*2^d.val ≤ c.val := by
      rw [he] at hle
      exact (Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide : 0 < 2))).mp hle
    apply WP.spec_bind (exact_scale_spec a d)
    intro o ho
    cases o with
    | none =>
      have hb : c.val ≤ U128.max := by rw [U128.max_eq]; exact U128.le_max c
      simp only [scalePost] at ho
      omega
    | some v =>
      have hv : v.val = a.val*2^d.val := ho
      apply WP.spec_bind (U128.sub_spec (x:=c) (y:=v) (by omega))
      intro t ht
      simp only [WP.spec_ok,diffPost]
      rw [he,← hv]
      simp only [mag,ht.1,← Nat.add_mul,Nat.sub_add_cancel (by omega : v.val ≤ c.val)]
  next h =>
    have hp : p.val ≤ r.val := by scalar_tac
    apply WP.spec_bind (U32.sub_spec hp)
    intro d hd
    have he : mag c r = (c.val*2^d.val)*2^p.val := by rw [hd.1]; exact scale_factor _ _ _ hp
    have hal : a.val ≤ c.val*2^d.val := by
      rw [he] at hle
      exact (Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide : 0 < 2))).mp hle
    have hbound : c.val*2^d.val ≤ 2*a.val := by
      rw [he,← Nat.mul_assoc] at hnear
      exact (Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide : 0 < 2))).mp hnear
    apply WP.spec_bind (exact_scale_spec c d)
    intro o ho
    cases o with
    | none =>
      simp only [scalePost,U128.max_eq] at ho
      have ha' : a.val ≤ 1298074214633706907132624082305024 := ha
      omega
    | some v =>
      have hv : v.val = c.val*2^d.val := ho
      apply WP.spec_bind (U128.sub_spec (x:=v) (y:=a) (by omega))
      intro t ht
      simp only [WP.spec_ok,diffPost]
      rw [he,← hv]
      simp only [mag,ht.1,← Nat.add_mul,Nat.sub_add_cancel (by omega : a.val ≤ v.val)]

def cmpPost (a b : Nat) (o : Option U8) : Prop :=
  match o with | none => False | some v => v.val = compareCode a b

theorem compare_ordered_sum_spec (a : U128) (p : U32) (b : U128) (q : U32) (c : U128) (r : U32)
    (ha : small a) (hc : small c) (horder : mag b q ≤ mag a p) :
    compare_ordered_sum a p b q c r ⦃ o => cmpPost (mag a p+mag b q) (mag c r) o ⦄ := by
  unfold compare_ordered_sum
  apply WP.spec_bind (compare_scaled_spec a p c r)
  intro cmp hcmp
  split
  next h =>
    have h2 : cmp.val = 2 := by simpa using congrArg (fun w : U8 => w.val) h
    have hlt := (compareCode_gt _ _).mp (hcmp.symm.trans h2)
    simp only [WP.spec_ok,cmpPost]
    symm; apply (compareCode_gt _ _).mpr; simp only [mag] at *; omega
  next h =>
    have h2 : cmp.val ≠ 2 := by intro hh; apply h; apply UScalar.eq_of_val_eq; simpa using hh
    split
    next he =>
      have h1 : cmp.val = 1 := by simpa using congrArg (fun w : U8 => w.val) he
      have heq := (compareCode_eq _ _).mp (hcmp.symm.trans h1)
      split
      next hb =>
        have hz : b.val = 0 := by simpa using congrArg (fun w : U128 => w.val) hb
        simp [WP.spec_ok,cmpPost,hz,heq,compareCode]
      next hb =>
        have hn : b.val ≠ 0 := by intro hh; apply hb; apply UScalar.eq_of_val_eq; simpa using hh
        have hp : 0 < mag b q := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
        simp only [WP.spec_ok,cmpPost]
        symm; apply (compareCode_gt _ _).mpr; simp only [mag] at *; omega
    next he =>
      have h1 : cmp.val ≠ 1 := by intro hh; apply he; apply UScalar.eq_of_val_eq; simpa using hh
      have hlt : mag a p < mag c r := by
        by_contra hn
        rcases lt_or_eq_of_le (Nat.le_of_not_gt hn) with hgt | heq
        · exact h2 (hcmp.trans ((compareCode_gt _ _).mpr hgt))
        · exact h1 (hcmp.trans ((compareCode_eq _ _).mpr heq.symm))
      have ha' : a.val ≤ 1298074214633706907132624082305024 := ha
      apply WP.spec_bind (U128.mul_spec (x:=a) (y:=2#u128) (by rw [U128.max_eq]; scalar_tac))
      intro aa haa
      have hd : aa.val*2^p.val = 2*(a.val*2^p.val) := by rw [haa]; simp; ring
      apply WP.spec_bind (compare_scaled_spec aa p c r)
      intro cc hcc
      rw [hd] at hcc
      split
      next hcc0 =>
        have h0 : cc.val = 0 := by simpa using congrArg (fun w : U8 => w.val) hcc0
        have hh := (compareCode_lt _ _).mp (hcc.symm.trans h0)
        simp only [WP.spec_ok,cmpPost]
        symm; apply (compareCode_lt _ _).mpr; simp only [mag] at *; omega
      next hcc0 =>
        have h0 : cc.val ≠ 0 := by intro hh; apply hcc0; apply UScalar.eq_of_val_eq; simpa using hh
        have hn : mag c r ≤ 2*mag a p := by
          by_contra hh; exact h0 (hcc.trans ((compareCode_lt _ _).mpr (Nat.lt_of_not_ge hh)))
        apply WP.spec_bind (close_difference_spec a p c r ha hc (Nat.le_of_lt hlt) hn)
        intro o ho
        cases o with
        | none => exact False.elim ho
        | some ds =>
          obtain ⟨d,s⟩ := ds
          have hh : mag d s + mag a p = mag c r := ho
          dsimp only
          apply WP.spec_bind (compare_scaled_spec b q d s)
          intro v hv
          simp only [WP.spec_ok,cmpPost,mag,hv] at ⊢
          simp only [mag] at hh
          have hcode : compareCode (a.val*2^p.val+b.val*2^q.val) (c.val*2^r.val) =
              compareCode (b.val*2^q.val) (d.val*2^s.val) := by
            rw [← hh, Nat.add_comm (a.val*2^p.val) (b.val*2^q.val)]
            simp [compareCode]
          exact hcode.symm

theorem compare_sum_spec (a : U128) (p : U32) (b : U128) (q : U32) (c : U128) (r : U32)
    (ha : small a) (hb : small b) (hc : small c) :
    compare_sum a p b q c r ⦃ o => cmpPost (mag a p+mag b q) (mag c r) o ⦄ := by
  unfold compare_sum
  apply WP.spec_bind (compare_scaled_spec a p b q)
  intro v hv
  split
  next h =>
    have h0 : v.val = 0 := by simpa using congrArg (fun w : U8 => w.val) h
    have hh := (compareCode_lt _ _).mp (hv.symm.trans h0)
    rw [Nat.add_comm (mag a p) (mag b q)]
    exact compare_ordered_sum_spec b q a p c r hb hc (Nat.le_of_lt hh)
  next h =>
    have h0 : v.val ≠ 0 := by intro hh; apply h; apply UScalar.eq_of_val_eq; simpa using hh
    have hh : mag b q ≤ mag a p := by
      by_contra hn; exact h0 (hv.trans ((compareCode_lt _ _).mpr (Nat.lt_of_not_ge hn)))
    exact compare_ordered_sum_spec a p b q c r ha hc hh

abbrev magnitude (x : BinaryParts) : Nat := mag x.coefficient x.power

def sumMag (x y : BinaryParts) : Nat :=
  if x.negative = y.negative then magnitude x+magnitude y
  else if magnitude x < magnitude y then magnitude y-magnitude x
  else magnitude x-magnitude y

def sumNegative (x y : BinaryParts) : Bool :=
  if x.negative = y.negative then x.negative
  else if magnitude x < magnitude y then y.negative
  else if magnitude y < magnitude x then x.negative else false

theorem compareCode_bound (a b : Nat) : compareCode a b ≤ 2 := by
  unfold compareCode
  split
  · decide
  · split <;> decide

theorem compareCode_difference (a b c : Nat) (h : a ≤ b) :
    2-compareCode (a+c) b = compareCode (b-a) c := by
  rcases lt_trichotomy (a+c) b with hl | he | hg
  · rw [(compareCode_lt _ _).mpr hl,(compareCode_gt _ _).mpr (by omega)]
  · rw [(compareCode_eq _ _).mpr he,(compareCode_eq _ _).mpr (by omega)]
  · rw [(compareCode_gt _ _).mpr hg,(compareCode_lt _ _).mpr (by omega)]

theorem reverse_compare_spec (a b c : Nat) (h : a ≤ b) (v : U8)
    (hv : v.val = compareCode (a+c) b) :
    (do let w ← 2#u8 - v; ok (some w)) ⦃ r => cmpPost (b-a) c r ⦄ := by
  have hb := compareCode_bound (a+c) b
  apply WP.spec_bind (U8.sub_spec (x:=2#u8) (y:=v) (by scalar_tac))
  intro w hw
  simp only [WP.spec_ok,cmpPost]
  rw [hw.1,show (2#u8).val = 2 by decide,hv,compareCode_difference a b c h]

theorem compare_twice_abs_spec (x y : BinaryParts) (c : U128) (r : U32)
    (hx : x.coefficient.val ≤ 2^109) (hy : y.coefficient.val ≤ 2^109) (hc : small c) :
    compare_twice_abs x y c r ⦃ o => cmpPost (2*sumMag x y) (mag c r) o ⦄ := by
  have hx' : x.coefficient.val ≤ 649037107316853453566312041152512 := hx
  have hy' : y.coefficient.val ≤ 649037107316853453566312041152512 := hy
  unfold compare_twice_abs
  apply WP.spec_bind (U128.mul_spec (x:=x.coefficient) (y:=2#u128) (by scalar_tac))
  intro a ha
  apply WP.spec_bind (U128.mul_spec (x:=y.coefficient) (y:=2#u128) (by scalar_tac))
  intro b hb
  have ha' : mag a x.power = 2*magnitude x := by simp only [mag,magnitude,ha]; simp; ring
  have hb' : mag b y.power = 2*magnitude y := by simp only [mag,magnitude,hb]; simp; ring
  have hab : small a := by unfold small; scalar_tac
  have hbb : small b := by unfold small; scalar_tac
  split
  next he =>
    apply WP.spec_mono (compare_sum_spec a x.power b y.power c r hab hbb hc)
    intro o ho
    rw [ha',hb'] at ho
    rw [sumMag,ite_eq_left he,Nat.mul_add]
    exact ho
  next he =>
    apply WP.spec_bind (compare_scaled_spec a x.power b y.power)
    intro v hv
    change v.val = compareCode (mag a x.power) (mag b y.power) at hv
    rw [ha',hb'] at hv
    split
    next h =>
      have h0 : v.val = 0 := by simpa using congrArg (fun w : U8 => w.val) h
      have hh := (compareCode_lt _ _).mp (hv.symm.trans h0)
      have hxy : magnitude x < magnitude y := by omega
      apply WP.spec_bind (compare_sum_spec a x.power c r b y.power hab hc hbb)
      intro o ho
      rw [ha',hb'] at ho
      cases o with
      | none => exact False.elim ho
      | some v =>
        dsimp only
        rw [sumMag,ite_eq_right he,ite_eq_left hxy,Nat.mul_sub_left_distrib]
        exact reverse_compare_spec (2*magnitude x) (2*magnitude y) (mag c r) (by omega) v ho
    next h =>
      have h0 : v.val ≠ 0 := by intro hh; apply h; apply UScalar.eq_of_val_eq; simpa using hh
      have hh : ¬ 2*magnitude x < 2*magnitude y := by intro hlt; exact h0 (hv.trans ((compareCode_lt _ _).mpr hlt))
      have hxy : ¬ magnitude x < magnitude y := by omega
      apply WP.spec_bind (compare_sum_spec b y.power c r a x.power hbb hc hab)
      intro o ho
      rw [ha',hb'] at ho
      cases o with
      | none => exact False.elim ho
      | some v =>
        dsimp only
        rw [sumMag,ite_eq_right he,ite_eq_right hxy,Nat.mul_sub_left_distrib]
        exact reverse_compare_spec (2*magnitude y) (2*magnitude x) (mag c r) (by omega) v ho

theorem sum_sign_spec (x y : BinaryParts) : sum_sign x y ⦃ r => r = sumNegative x y ⦄ := by
  unfold sum_sign sumNegative
  split
  next h => simp [WP.spec_ok,h]
  next h =>
    apply WP.spec_bind (compare_scaled_spec x.coefficient x.power y.coefficient y.power)
    intro v hv
    change v.val = compareCode (magnitude x) (magnitude y) at hv
    split
    next h0 =>
      have h0' : v.val = 0 := by simpa using congrArg (fun w : U8 => w.val) h0
      simp [WP.spec_ok,(compareCode_lt _ _).mp (hv.symm.trans h0')]
    next h0 =>
      have hn : ¬ magnitude x < magnitude y := by
        intro hh; apply h0; apply UScalar.eq_of_val_eq; rw [hv,(compareCode_lt _ _).mpr hh]; decide
      split
      next h2 =>
        have h2' : v.val = 2 := by simpa using congrArg (fun w : U8 => w.val) h2
        simp [WP.spec_ok,hn,(compareCode_gt _ _).mp (hv.symm.trans h2')]
      next h2 =>
        have hn' : ¬ magnitude y < magnitude x := by
          intro hh; apply h2; apply UScalar.eq_of_val_eq; rw [hv,(compareCode_gt _ _).mpr hh]; decide
        simp [WP.spec_ok,hn,hn']

theorem round_sum_loop_spec (x y : BinaryParts) (shift : U32)
    (hx : x.coefficient.val ≤ 2^109) (hy : y.coefficient.val ≤ 2^109) (hs : shift.val ≤ 1074) :
    round_sum_loop x y shift 0#u64 INF
      ⦃ r => signedSearchPost (2*sumMag x y) 1 shift.val false (sumNegative x y) r ⦄ := by
  let target := 2*sumMag x y
  have hinf : INF.val = infinityIndex := by unfold INF infinityIndex; rfl
  unfold round_sum_loop
  apply loop.spec_decr_nat (fun (t : U64 × U64) => t.2.val-t.1.val)
    (fun t => t.1.val ≤ t.2.val ∧ t.2.val ≤ infinityIndex ∧
      (0 < t.1.val → goesRight target 1 shift.val false (t.1.val-1)) ∧
      (t.2.val < infinityIndex → ¬ goesRight target 1 shift.val false t.2.val)) _ _ _ ?_ ?_
  · rintro ⟨lo,hi⟩ ⟨hle,hhi,hlo,hup⟩
    dsimp only at hle hhi hlo hup ⊢
    unfold round_sum_loop.body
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
        obtain ⟨hvc,hvp⟩ := parts_index _ _ ho
        rw [hmi] at hvc hvp
        obtain ⟨hmant,hpow,_⟩ := partsPost_valid _ _ ho
        have hmant' : v.coefficient.val ≤ 9007199254740991 := hmant
        dsimp only
        apply WP.spec_bind (U128.mul_spec (x:=2#u128) (y:=v.coefficient) (by scalar_tac))
        intro twice ht
        apply WP.spec_bind (U128.add_spec (x:=twice) (y:=1#u128) (by scalar_tac))
        intro c hc
        have hc' : c.val = 2*v.coefficient.val+1 := by scalar_tac
        have hcb : small c := by unfold small; scalar_tac
        have hmidpoint : midpoint mid.val = c.val * 2^v.power.val := by rw [midpoint_coeff, hc',hvc,hvp]
        apply WP.spec_bind (U32.add_spec (x:=v.power) (y:=shift) (by scalar_tac))
        intro power hpower
        apply WP.spec_bind (compare_twice_abs_spec x y c power hx hy hcb)
        intro result hresult
        cases result with
        | none => exact False.elim hresult
        | some cmp =>
          have hcmp' : cmp.val = compareCode target (boundary 1 shift.val false mid.val) := by
            have hh : cmp.val = compareCode (2*sumMag x y) (c.val*2^power.val) := hresult
            rw [hh,boundary,hmidpoint,hpower]
            simp [target,pow_add,Nat.mul_assoc]
          dsimp only
          split
          next h =>
            have hc2 : cmp.val = 2 := by simpa using congrArg (fun x : U8 => x.val) h
            have hr : goesRight target 1 shift.val false mid.val := Or.inl ((compareCode_gt _ _).mp (hcmp'.symm.trans hc2))
            apply WP.spec_bind (U64.add_spec (x:=mid) (y:=1#u64) (by rw [hmax]; scalar_tac))
            intro next hn
            simp only [WP.spec_ok]
            have hn' : next.val = mid.val+1 := by scalar_tac
            refine ⟨by omega,hhi,?_,hup,by omega⟩
            intro _
            rwa [hn',Nat.add_sub_cancel]
          next h =>
            have hc2 : cmp.val ≠ 2 := by intro hh; apply h; apply UScalar.eq_of_val_eq; simpa using hh
            split
            next he =>
              have hc1 : cmp.val = 1 := by simpa using congrArg (fun x : U8 => x.val) he
              have heq := (compareCode_eq _ _).mp (hcmp'.symm.trans hc1)
              step as ⟨parity,hparity⟩
              have hp' : parity.val = mid.val%2 := by scalar_tac
              split
              next hp =>
                have hone : parity.val = 1 := by simpa using congrArg (fun x : U64 => x.val) hp
                have hr : goesRight target 1 shift.val false mid.val := Or.inr ⟨heq.symm,hp'.symm.trans hone⟩
                apply WP.spec_bind (U64.add_spec (x:=mid) (y:=1#u64) (by rw [hmax]; scalar_tac))
                intro next hn
                simp only [WP.spec_ok]
                have hn' : next.val = mid.val+1 := by scalar_tac
                refine ⟨by omega,hhi,?_,hup,by omega⟩
                intro _
                rwa [hn',Nat.add_sub_cancel]
              next hp =>
                have hn : mid.val%2 ≠ 1 := by intro hh; apply hp; apply UScalar.eq_of_val_eq; simpa [hp'] using hh
                simp only [WP.spec_ok]
                refine ⟨hml,le_trans (le_of_lt hmh) hhi,hlo,?_,by omega⟩
                intro _ hr
                rcases hr with hr | ⟨_,hr⟩ <;> omega
            next he =>
              have hc1 : cmp.val ≠ 1 := by intro hh; apply he; apply UScalar.eq_of_val_eq; simpa using hh
              have hless : target < boundary 1 shift.val false mid.val := by
                have hne : target ≠ boundary 1 shift.val false mid.val := by
                  intro hh; exact hc1 (hcmp'.trans ((compareCode_eq _ _).mpr hh))
                have hng : ¬ boundary 1 shift.val false mid.val < target := by
                  intro hh; exact hc2 (hcmp'.trans ((compareCode_gt _ _).mpr hh))
                omega
              simp only [WP.spec_ok]
              refine ⟨hml,le_trans (le_of_lt hmh) hhi,hlo,?_,by omega⟩
              intro _ hr
              rcases hr with hr | ⟨hr,_⟩ <;> omega
    next hn =>
      have hn' : ¬ lo.val < hi.val := hn
      have heq : lo.val = hi.val := by omega
      have hcut : cut target 1 shift.val false lo.val := ⟨by omega,hlo,by rwa [heq]⟩
      apply WP.spec_bind (sum_sign_spec x y)
      intro sign hsign
      split
      next hn =>
        apply WP.spec_bind (negate_word_spec lo)
        intro w hw
        simp only [WP.spec_ok,signedSearchPost]
        exact ⟨lo.val,hcut,by simp [← hsign,hn,hw]⟩
      next hn =>
        simp only [WP.spec_ok,signedSearchPost]
        exact ⟨lo.val,hcut,by simp [← hsign,hn]⟩
  · have hz : (0#u64).val = 0 := by decide
    simp [hinf,hz]


theorem signed_sum_identity (a b : Nat) (s t : Bool) :
    signedCoeff (if s = t then s else if a < b then t else if b < a then s else false)
      (if s = t then a+b else if a < b then b-a else a-b) =
      signedCoeff s a + signedCoeff t b := by
  by_cases hab : a < b <;> by_cases hba : b < a <;>
    cases s <;> cases t <;> simp [signedCoeff,hab,hba] <;> omega

/-- The selected magnitude and sign are a signed representation of the exact sum. -/
theorem sumMag_signed (x y : BinaryParts) :
    signedCoeff (sumNegative x y) (sumMag x y) = signedScaled x + signedScaled y :=
  signed_sum_identity (magnitude x) (magnitude y) x.negative y.negative

theorem sumMag_abs (x y : BinaryParts) :
    (sumMag x y : ℝ) = |scaledSigned x + scaledSigned y| := by
  have h := sumMag_signed x y
  have hr : ((signedCoeff (sumNegative x y) (sumMag x y) : Int) : ℝ) =
      scaledSigned x + scaledSigned y := by rw [h]; simp [scaledSigned]
  rw [← hr]
  cases hs : sumNegative x y <;>
    simp [hs,signedCoeff,abs_of_nonneg (show (0:ℝ) ≤ (sumMag x y : ℝ) by positivity)]

theorem sumNegative_zero (x y : BinaryParts) (h : sumMag x y = 0) :
    sumNegative x y = (x.negative && y.negative) := by
  by_cases hxy : magnitude x < magnitude y <;>
    by_cases hyx : magnitude y < magnitude x <;>
    cases hx : x.negative <;> cases hy : y.negative <;>
    simp [sumMag,sumNegative,hx,hy,hxy,hyx] at h ⊢ <;>
    simp only [mag,magnitude] at * <;> omega

theorem round_sum_spec (x y : BinaryParts) (shift : U32)
    (hx : x.coefficient.val ≤ 2^109) (hy : y.coefficient.val ≤ 2^109) (hs : shift.val ≤ 1074) :
    round_sum x y shift ⦃ r => nearestPost (|scaledSigned x+scaledSigned y|/2^shift.val) (sumNegative x y) r ⦄ := by
  unfold round_sum
  apply WP.spec_mono (round_sum_loop_spec x y shift hx hy hs)
  intro r hr
  cases r with
  | none => exact hr
  | some w =>
    obtain ⟨k,hk,hw⟩ := hr
    have hh := linear_cut_nearest (2*sumMag x y) 1 shift.val k (by decide) hk
    push_cast at hh
    have he : (2*(sumMag x y : ℝ))/(2*(1:ℝ)*2^shift.val) = |scaledSigned x+scaledSigned y|/2^shift.val := by
      rw [sumMag_abs]
      ring
    rw [he] at hh
    exact ⟨k,hh,hw⟩

def wideAddPost (a b : Nat) (r : Option U64) : Prop :=
  ∃ x, partsPost a x ∧ match x with
    | none => r = none
    | some x => ∃ y, partsPost b y ∧ match y with
      | none => r = none
      | some y => nearestPost |scaledSigned x+scaledSigned y| (sumNegative x y) r

theorem wide_add_words_spec (a b : U64) : wide_add_words a b ⦃ r => wideAddPost a.val b.val r ⦄ := by
  unfold wide_add_words
  apply WP.spec_bind (binary_parts_spec a)
  intro x hx
  cases x with
  | none => simp only [WP.spec_ok,wideAddPost]; exact ⟨none,hx,True.intro⟩
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro y hy
    cases y with
    | none => simp only [WP.spec_ok,wideAddPost]; exact ⟨some x,hx,none,hy,True.intro⟩
    | some y =>
      have hx' := (partsPost_valid _ _ hx).1
      have hy' := (partsPost_valid _ _ hy).1
      unfold mantissaMax at hx' hy'
      dsimp only
      apply WP.spec_mono (round_sum_spec x y 0#u32 (by omega) (by omega) (by decide))
      intro r hr
      exact ⟨some x,hx,some y,hy,by simpa using hr⟩

theorem wide_sub_words_spec (a b : U64) : wide_sub_words a b ⦃ r => wideAddPost a.val (flipped b.val) r ⦄ := by
  unfold wide_sub_words
  apply WP.spec_bind (negate_word_spec b)
  intro w hw
  apply WP.spec_mono (wide_add_words_spec a w)
  intro r hr
  rwa [hw] at hr

/-- The mathematical FMA target is the exact sum of the unrounded product
    and addend, scaled back to min-subnormal units. -/
def wideFmaPost (a b c : Nat) (r : Option U64) : Prop :=
  ∃ x, partsPost a x ∧ match x with
    | none => r = none
    | some x => ∃ y, partsPost b y ∧ match y with
      | none => r = none
      | some y => ∃ z, partsPost c z ∧ match z with
        | none => r = none
        | some z => ∃ prod addend : BinaryParts,
            prod.negative = (x.negative != y.negative) ∧
            prod.coefficient.val = x.coefficient.val*y.coefficient.val ∧
            prod.power.val = x.power.val+y.power.val ∧
            addend.negative = z.negative ∧ addend.coefficient = z.coefficient ∧
            addend.power.val = z.power.val+1074 ∧
            nearestPost |scaledSigned x*scaledSigned y/2^1074 + scaledSigned z| (sumNegative prod addend) r

theorem wide_fma_words_spec (a b c : U64) : wide_fma_words a b c ⦃ r => wideFmaPost a.val b.val c.val r ⦄ := by
  unfold wide_fma_words
  apply WP.spec_bind (binary_parts_spec a)
  intro x hx
  cases x with
  | none => simp only [WP.spec_ok,wideFmaPost]; exact ⟨none,hx,True.intro⟩
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro y hy
    cases y with
    | none => simp only [WP.spec_ok,wideFmaPost]; exact ⟨some x,hx,none,hy,True.intro⟩
    | some y =>
      dsimp only
      apply WP.spec_bind (binary_parts_spec c)
      intro z hz
      cases z with
      | none => simp only [WP.spec_ok,wideFmaPost]; exact ⟨some x,hx,some y,hy,none,hz,True.intro⟩
      | some z =>
        obtain ⟨hxm,hxp,_⟩ := partsPost_valid _ _ hx
        obtain ⟨hym,hyp,_⟩ := partsPost_valid _ _ hy
        obtain ⟨hzm,hzp,_⟩ := partsPost_valid _ _ hz
        have hprod := Nat.mul_le_mul hxm hym
        unfold mantissaMax at hprod hzm
        dsimp only
        apply WP.spec_bind (U128.mul_spec (x:=x.coefficient) (y:=y.coefficient) (by rw [U128.max_eq]; omega))
        intro n hn
        apply WP.spec_bind (U32.add_spec (x:=x.power) (y:=y.power) (by scalar_tac))
        intro p hp
        apply WP.spec_bind (U32.add_spec (x:=z.power) (y:=1074#u32) (by scalar_tac))
        intro q hq
        let prod : BinaryParts := ⟨x.negative != y.negative,n,p⟩
        let addend : BinaryParts := {z with power := q}
        have hq' : addend.power.val = z.power.val+1074 := by dsimp [addend]; scalar_tac
        apply WP.spec_mono (round_sum_spec prod addend 1074#u32 (by dsimp [prod]; omega) (by dsimp [addend]; omega) (by decide))
        intro r hr
        refine ⟨some x,hx,some y,hy,some z,hz,prod,addend,rfl,hn,hp,rfl,rfl,hq',?_⟩
        have he := fma_exact_target x y z prod addend rfl hn hp rfl rfl hq'
        have hpos : (0:ℝ) ≤ 2^1074 := by positivity
        rw [← he,abs_div,abs_of_nonneg hpos]
        exact hr

/-- Nonfinite input classification is independent of the executable search. -/
def finiteInput (w : Nat) : Prop := w / fractionUnit % 2048 ≠ 2047

theorem parts_admission (w : Nat) (o : Option BinaryParts) (h : partsPost w o) :
    o.isSome = true ↔ finiteInput w := by
  cases o <;> simp [partsPost,finiteInput] at h ⊢ <;> tauto

theorem nearestPost_admits (x : ℝ) (s : Bool) (r : Option U64) (h : nearestPost x s r) :
    r.isSome = true := by cases r <;> simp_all [nearestPost]

theorem wide_add_admission (a b : Nat) (r : Option U64) (h : wideAddPost a b r) :
    r.isSome = true ↔ finiteInput a ∧ finiteInput b := by
  obtain ⟨x,hx,h⟩ := h
  cases x with
  | none =>
    have ha := parts_admission a none hx
    simp at ha
    simp only [wideAddPost] at h
    subst r
    simp [ha]
  | some x =>
    have ha : finiteInput a := (parts_admission a (some x) hx).mp rfl
    obtain ⟨y,hy,h⟩ := h
    cases y with
    | none =>
      have hb := parts_admission b none hy
      simp at hb
      change r = none at h
      subst r
      simp [hb]
    | some y =>
      have hb : finiteInput b := (parts_admission b (some y) hy).mp rfl
      exact ⟨fun _ => ⟨ha,hb⟩,fun _ => nearestPost_admits _ _ _ h⟩

theorem finiteInput_flip (w : U64) : finiteInput (flipped w.val) ↔ finiteInput w.val := by
  have hw := w.hBounds
  unfold finiteInput fractionUnit flipped sign
  by_cases h : w.val < 9223372036854775808 <;> simp only [h,ite_true,ite_false] <;> omega

theorem wide_fma_admission (a b c : Nat) (r : Option U64) (h : wideFmaPost a b c r) :
    r.isSome = true ↔ finiteInput a ∧ finiteInput b ∧ finiteInput c := by
  obtain ⟨x,hx,h⟩ := h
  cases x with
  | none =>
    have ha := parts_admission a none hx
    simp at ha
    change r = none at h
    subst r
    simp [ha]
  | some x =>
    have ha : finiteInput a := (parts_admission a (some x) hx).mp rfl
    obtain ⟨y,hy,h⟩ := h
    cases y with
    | none =>
      have hb := parts_admission b none hy
      simp at hb
      change r = none at h
      subst r
      simp [hb]
    | some y =>
      have hb : finiteInput b := (parts_admission b (some y) hy).mp rfl
      obtain ⟨z,hz,h⟩ := h
      cases z with
      | none =>
        have hc := parts_admission c none hz
        simp at hc
        change r = none at h
        subst r
        simp [hc]
      | some z =>
        have hc : finiteInput c := (parts_admission c (some z) hz).mp rfl
        obtain ⟨_,_,_,_,_,_,_,_,hn⟩ := h
        exact ⟨fun _ => ⟨ha,hb,hc⟩,fun _ => nearestPost_admits _ _ _ hn⟩

/-- Total admission on every finite input; infinity is a successful output. -/
theorem wide_add_total (a b : U64) : wide_add_words a b ⦃ r =>
    wideAddPost a.val b.val r ∧ (r.isSome = true ↔ finiteInput a.val ∧ finiteInput b.val) ⦄ := by
  apply WP.spec_mono (wide_add_words_spec a b)
  intro r hr
  exact ⟨hr,wide_add_admission _ _ _ hr⟩

theorem wide_sub_total (a b : U64) : wide_sub_words a b ⦃ r =>
    wideAddPost a.val (flipped b.val) r ∧ (r.isSome = true ↔ finiteInput a.val ∧ finiteInput b.val) ⦄ := by
  apply WP.spec_mono (wide_sub_words_spec a b)
  intro r hr
  refine ⟨hr,?_⟩
  rw [wide_add_admission _ _ _ hr,finiteInput_flip b]

theorem wide_fma_total (a b c : U64) : wide_fma_words a b c ⦃ r =>
    wideFmaPost a.val b.val c.val r ∧ (r.isSome = true ↔ finiteInput a.val ∧ finiteInput b.val ∧ finiteInput c.val) ⦄ := by
  apply WP.spec_mono (wide_fma_words_spec a b c)
  intro r hr
  exact ⟨hr,wide_fma_admission _ _ _ _ hr⟩

end AxiomADResearch.NativeWideRoundedProof
