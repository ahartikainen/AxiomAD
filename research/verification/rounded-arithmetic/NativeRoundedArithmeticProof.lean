import RoundedArithmetic
import NativeBinary64Rounding
import NativeNegateWord

namespace AxiomADResearch.NativeRoundedArithmeticProof
open Aeneas Aeneas.Std Result ControlFlow native_guards rounded_arithmetic
open NativeBinary64Scale NativeBinary64Cells NativeBinary64Arithmetic NativeBinary64Rounding NativeNegateWord
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 4096

/-- Twice the geometric midpoint, expressed in units of the minimum subnormal. -/
def midpoint (k : Nat) : Nat := indexMagnitude k + indexMagnitude (k+1)

def boundary (d shift : Nat) (squared : Bool) (k : Nat) : Nat :=
  if squared then midpoint k * midpoint k else midpoint k * d * 2^shift

def goesRight (target d shift : Nat) (squared : Bool) (k : Nat) : Prop :=
  boundary d shift squared k < target ∨
    boundary d shift squared k = target ∧ k % 2 = 1

def cut (target d shift : Nat) (squared : Bool) (k : Nat) : Prop :=
  k ≤ infinityIndex ∧ (0 < k → goesRight target d shift squared (k-1)) ∧
    (k < infinityIndex → ¬ goesRight target d shift squared k)

abbrev valid (d shift : Nat) : Prop := 0 < d ∧ d ≤ mantissaMax ∧ shift ≤ 2045

def searchPost (target d shift : Nat) (squared : Bool) (r : Option U64) : Prop :=
  match r with
  | none => False
  | some w => cut target d shift squared w.val

theorem midpoint_coeff (k : Nat) : midpoint k = (2*indexCoeff k+1)*2^indexPower k := by
  unfold midpoint
  rw [index_succ]
  unfold indexMagnitude
  ring

theorem midpoint_strictMono : StrictMono midpoint := by
  intro a b hab
  unfold midpoint
  exact Nat.add_lt_add (index_strictMono hab) (index_strictMono (by omega))

theorem boundary_strictMono (d shift : Nat) (squared : Bool) (hd : 0 < d) :
    StrictMono (boundary d shift squared) := by
  intro a b hab
  have h := midpoint_strictMono hab
  cases squared
  · simp only [boundary,Bool.false_eq_true,ite_false]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h hd) (Nat.pow_pos (by decide))
  · simp only [boundary,ite_true]
    exact Nat.mul_self_lt_mul_self h

theorem goesRight_down (target d shift : Nat) (squared : Bool) (hd : 0 < d)
    {a b : Nat} (hab : a < b) (h : goesRight target d shift squared b) :
    goesRight target d shift squared a := by
  have hm := boundary_strictMono d shift squared hd hab
  rcases h with h | ⟨h,_⟩ <;> exact Or.inl (by omega)

theorem cut_unique (target d shift : Nat) (squared : Bool) (hd : 0 < d)
    {a b : Nat} (ha : cut target d shift squared a) (hb : cut target d shift squared b) : a = b := by
  obtain ⟨ha0,hal,hau⟩ := ha
  obtain ⟨hb0,hbl,hbu⟩ := hb
  by_contra hn
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · have hh := hbl (by omega)
    apply hau (by omega)
    by_cases he : a = b-1
    · rwa [he]
    · exact goesRight_down target d shift squared hd (by omega) hh
  · have hh := hal (by omega)
    apply hbu (by omega)
    by_cases he : b = a-1
    · rwa [he]
    · exact goesRight_down target d shift squared hd (by omega) hh

theorem round_midpoints_loop_spec (n : U128) (p : U32) (d : U128) (shift : U32) (squared : Bool)
    (hv : valid d.val shift.val) :
    round_midpoints_loop n p d shift squared 0#u64 INFINITY
      ⦃ r => searchPost (n.val*2^p.val) d.val shift.val squared r ⦄ := by
  let target := n.val*2^p.val
  have hinf : INFINITY.val = infinityIndex := by unfold INFINITY infinityIndex; rfl
  unfold round_midpoints_loop
  apply loop.spec_decr_nat (fun (t : U64 × U64) => t.2.val-t.1.val)
    (fun t => t.1.val ≤ t.2.val ∧ t.2.val ≤ infinityIndex ∧
      (0 < t.1.val → goesRight target d.val shift.val squared (t.1.val-1)) ∧
      (t.2.val < infinityIndex → ¬ goesRight target d.val shift.val squared t.2.val)) _ _ _ ?_ ?_
  · rintro ⟨lo,hi⟩ ⟨hle,hhi,hlo,hup⟩
    dsimp only at hle hhi hlo hup ⊢
    unfold round_midpoints_loop.body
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
        obtain ⟨hd,hdb,hshift⟩ := hv
        have hmant' : v.coefficient.val ≤ 9007199254740991 := hmant
        dsimp only
        apply WP.spec_bind (U128.mul_spec (x:=2#u128) (y:=v.coefficient) (by scalar_tac))
        intro twice ht
        apply WP.spec_bind (U128.add_spec (x:=twice) (y:=1#u128) (by scalar_tac))
        intro c hc
        have hc' : c.val = 2*v.coefficient.val+1 := by scalar_tac
        have hcb : c.val ≤ 18014398509481983 := by unfold mantissaMax at hmant; omega
        have hmidpoint : midpoint mid.val = c.val * 2^v.power.val := by rw [midpoint_coeff, hc',hvc,hvp]
        have hcmp : (if squared then (do
              let i2 ← c * c
              let i3 ← 2#u32 * v.power
              compare_scaled n p i2 i3)
            else (do
              let i2 ← c * d
              let i3 ← v.power + shift
              compare_scaled n p i2 i3)) ⦃ r => r.val = compareCode target (boundary d.val shift.val squared mid.val) ⦄ := by
          cases squared
          · simp only [Bool.false_eq_true,ite_false]
            apply WP.spec_bind (U128.mul_spec (x:=c) (y:=d) (by
              rw [U128.max_eq]
              have hh := Nat.mul_le_mul hcb hdb
              unfold mantissaMax at hh
              omega))
            intro t hh
            apply WP.spec_bind (U32.add_spec (x:=v.power) (y:=shift) (by scalar_tac))
            intro q hq
            apply WP.spec_mono (compare_scaled_spec n p t q)
            intro cmp he
            rw [he,hh,hq,boundary,hmidpoint]
            simp only [Bool.false_eq_true,ite_false,pow_add]
            congr 1
            ac_rfl
          · simp only [ite_true]
            apply WP.spec_bind (U128.mul_spec (x:=c) (y:=c) (by
              rw [U128.max_eq]
              have hh := Nat.mul_le_mul hcb hcb
              omega))
            intro t hh
            apply WP.spec_bind (U32.mul_spec (x:=2#u32) (y:=v.power) (by scalar_tac))
            intro q hq
            have hq' : q.val = v.power.val+v.power.val := by scalar_tac
            apply WP.spec_mono (compare_scaled_spec n p t q)
            intro cmp he
            rw [he,hh,hq',boundary,hmidpoint]
            simp only [ite_true,pow_add]
            congr 1
            ac_rfl
        apply WP.spec_bind hcmp
        intro cmp hcmp'
        split
        next h =>
          have hc2 : cmp.val = 2 := by simpa using congrArg (fun x : U8 => x.val) h
          have hr : goesRight target d.val shift.val squared mid.val := Or.inl ((compareCode_gt _ _).mp (hcmp'.symm.trans hc2))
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
              have hr : goesRight target d.val shift.val squared mid.val := Or.inr ⟨heq.symm,hp'.symm.trans hone⟩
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
            have hless : target < boundary d.val shift.val squared mid.val := by
              have hne : target ≠ boundary d.val shift.val squared mid.val := by
                intro hh; exact hc1 (hcmp'.trans ((compareCode_eq _ _).mpr hh))
              have hng : ¬ boundary d.val shift.val squared mid.val < target := by
                intro hh; exact hc2 (hcmp'.trans ((compareCode_gt _ _).mpr hh))
              omega
            simp only [WP.spec_ok]
            refine ⟨hml,le_trans (le_of_lt hmh) hhi,hlo,?_,by omega⟩
            intro _ hr
            rcases hr with hr | ⟨hr,_⟩ <;> omega
    next hn =>
      have hn' : ¬ lo.val < hi.val := hn
      have heq : lo.val = hi.val := by omega
      simp only [WP.spec_ok,searchPost,cut]
      exact ⟨by omega,hlo,by rwa [heq]⟩
  · have hz : (0#u64).val = 0 := by decide
    simp [hinf,hz]

theorem round_midpoints_spec (n : U128) (p : U32) (d : U128) (shift : U32) (squared : Bool) :
    round_midpoints n p d shift squared ⦃ r =>
      if valid d.val shift.val then searchPost (n.val*2^p.val) d.val shift.val squared r else r = none ⦄ := by
  classical
  unfold round_midpoints
  split
  next h =>
    have he : d.val = 0 := by simpa using congrArg (fun x : U128 => x.val) h
    simp [WP.spec_ok,valid,he]
  next h =>
    have hd : 0 < d.val := by
      by_contra hn
      apply h
      apply UScalar.eq_of_val_eq
      simp; omega
    split
    next h =>
      have h' : mantissaMax < d.val := h
      simp [WP.spec_ok,valid,show ¬ d.val ≤ mantissaMax by omega]
    next h =>
      have h' : ¬ mantissaMax < d.val := h
      split
      next h =>
        have hs : 2045 < shift.val := h
        simp [WP.spec_ok,valid,show ¬ shift.val ≤ 2045 by omega]
      next h =>
        have hs : ¬ 2045 < shift.val := h
        have hv : valid d.val shift.val := ⟨hd,by omega,by omega⟩
        apply WP.spec_mono (round_midpoints_loop_spec n p d shift squared hv)
        intro r hr
        rw [ite_eq_left hv]
        exact hr

def signedSearchPost (target d shift : Nat) (squared negative : Bool) (r : Option U64) : Prop :=
  match r with
  | none => False
  | some w => ∃ k, cut target d shift squared k ∧ w.val = (if negative then flipped k else k)

theorem rounded_ratio_word_spec (n : U128) (p : U32) (d : U128) (shift : U32) (negative : Bool)
    (hp : p.val ≤ 4090) (hv : valid d.val shift.val) :
    rounded_ratio_word n p d shift negative ⦃ r =>
      signedSearchPost (n.val*2^(p.val+1)) d.val shift.val false negative r ⦄ := by
  classical
  unfold rounded_ratio_word
  split
  next h =>
    have h' : 4090 < p.val := h
    omega
  next h =>
    apply WP.spec_bind (U32.add_spec (x:=p) (y:=1#u32) (by scalar_tac))
    intro i hi
    have hi' : i.val = p.val+1 := by scalar_tac
    apply WP.spec_bind (round_midpoints_spec n i d shift false)
    intro r hr
    rw [hi',ite_eq_left hv] at hr
    cases r with
    | none => exact False.elim hr
    | some w =>
      dsimp only
      split
      next hn =>
        apply WP.spec_bind (negate_word_spec w)
        intro res hres
        simp only [WP.spec_ok,signedSearchPost]
        exact ⟨w.val,hr,by simp [hn,hres]⟩
      next hn =>
        simp only [WP.spec_ok,signedSearchPost]
        exact ⟨w.val,hr,by simp [hn]⟩

/-- Global nearest-even criterion on finite magnitudes plus the virtual
    overflow neighbor. Unlike the existing finite-only criterion, the
    virtual index is allowed as the answer. -/
def nearestExtended (x : ℝ) (k : Nat) : Prop :=
  0 ≤ x ∧ k ≤ infinityIndex ∧ ∀ j ≤ infinityIndex,
    |x - (indexMagnitude k : ℝ)| ≤ |x - (indexMagnitude j : ℝ)| ∧
    (j ≠ k → k % 2 ≠ 0 → |x - (indexMagnitude k : ℝ)| < |x - (indexMagnitude j : ℝ)|)

def realCut (x : ℝ) (k : Nat) : Prop :=
  0 ≤ x ∧ k ≤ infinityIndex ∧
    (0 < k → (midpoint (k-1) : ℝ) < 2*x ∨ (midpoint (k-1) : ℝ) = 2*x ∧ k % 2 = 0) ∧
    (k < infinityIndex → 2*x < (midpoint k : ℝ) ∨ 2*x = (midpoint k : ℝ) ∧ k % 2 = 0)

theorem realCut_nearest (x : ℝ) (k : Nat) (h : realCut x k) : nearestExtended x k := by
  obtain ⟨hx,hk,hl,hu⟩ := h
  refine ⟨hx,hk,?_⟩
  intro j hj
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have hlow := hl (by omega)
    have hjk : (indexMagnitude j : ℝ) < indexMagnitude k := by exact_mod_cast index_strictMono hlt
    have hprev : (indexMagnitude j : ℝ) ≤ indexMagnitude (k-1) := by
      exact_mod_cast index_strictMono.monotone (show j ≤ k-1 by omega)
    have he : (midpoint (k-1) : ℝ) = (indexMagnitude (k-1) : ℝ)+indexMagnitude k := by
      unfold midpoint
      rw [show k-1+1 = k by omega]
      push_cast; rfl
    rw [he] at hlow
    have hb : (indexMagnitude j : ℝ) + indexMagnitude k ≤ 2*x := by
      rcases hlow with h | ⟨h,_⟩ <;> linarith
    have hnon : 0 ≤ x-(indexMagnitude j : ℝ) := by linarith
    rw [abs_of_nonneg hnon]
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    intro _ hodd
    have hs : (indexMagnitude j : ℝ) + indexMagnitude k < 2*x := by
      rcases hlow with h | ⟨_,hev⟩
      · linarith
      · exact False.elim (hodd hev)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · subst j
    exact ⟨le_rfl,fun hn => False.elim (hn rfl)⟩
  · have hupper := hu (by omega)
    have hjk : (indexMagnitude k : ℝ) < indexMagnitude j := by exact_mod_cast index_strictMono hgt
    have hnext : (indexMagnitude (k+1) : ℝ) ≤ indexMagnitude j := by
      exact_mod_cast index_strictMono.monotone (show k+1 ≤ j by omega)
    have he : (midpoint k : ℝ) = (indexMagnitude k : ℝ)+indexMagnitude (k+1) := by
      unfold midpoint; push_cast; rfl
    rw [he] at hupper
    have hb : 2*x ≤ (indexMagnitude k : ℝ)+indexMagnitude j := by
      rcases hupper with h | ⟨h,_⟩ <;> linarith
    have hnon : x-(indexMagnitude j : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hnon]
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    intro _ hodd
    have hs : 2*x < (indexMagnitude k : ℝ)+indexMagnitude j := by
      rcases hupper with h | ⟨_,hev⟩
      · linarith
      · exact False.elim (hodd hev)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- A monotone real embedding of the comparison boundaries transports
    the two adjacent integer inequalities, including tie parity. -/
theorem cut_real (target d shift : Nat) (squared : Bool) (k : Nat) (x : ℝ)
    (hx : 0 ≤ x) (h : cut target d shift squared k)
    (hlt : ∀ j, boundary d shift squared j < target ↔ (midpoint j : ℝ) < 2*x)
    (heq : ∀ j, boundary d shift squared j = target ↔ (midpoint j : ℝ) = 2*x) : realCut x k := by
  obtain ⟨hk,hl,hu⟩ := h
  refine ⟨hx,hk,?_,?_⟩
  · intro hp
    rcases hl hp with ht | ⟨ht,ho⟩
    · exact Or.inl ((hlt _).mp ht)
    · exact Or.inr ⟨(heq _).mp ht,by omega⟩
  · intro hp
    have hn := hu hp
    rcases lt_trichotomy (2*x) (midpoint k : ℝ) with hlt' | heq' | hgt'
    · exact Or.inl hlt'
    · refine Or.inr ⟨heq',?_⟩
      by_contra hh
      exact hn (Or.inr ⟨(heq _).mpr heq'.symm,by omega⟩)
    · exact False.elim (hn (Or.inl ((hlt _).mpr hgt')))

theorem linear_cut_nearest (target d shift k : Nat) (hd : 0 < d)
    (h : cut target d shift false k) :
    nearestExtended ((target : ℝ)/(2*(d:ℝ)*2^shift)) k := by
  let x : ℝ := (target : ℝ)/(2*(d:ℝ)*2^shift)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hscale : 0 < (d:ℝ)*2^shift := by positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hfactor : 2*x = (target:ℝ)/((d:ℝ)*2^shift) := by dsimp [x]; ring
  apply realCut_nearest x k
  apply cut_real target d shift false k x hx h
  · intro j
    rw [hfactor,lt_div_iff₀ hscale]
    simp only [boundary,Bool.false_eq_true,ite_false]
    norm_cast
    rw [Nat.mul_assoc]
  · intro j
    rw [hfactor,eq_div_iff (ne_of_gt hscale)]
    simp only [boundary,Bool.false_eq_true,ite_false]
    norm_cast
    rw [Nat.mul_assoc]

theorem squared_cut_nearest (target d shift k : Nat)
    (h : cut target d shift true k) : nearestExtended (Real.sqrt (target:ℝ)/2) k := by
  let x := Real.sqrt (target:ℝ)/2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hfactor : 2*x = Real.sqrt (target:ℝ) := by dsimp [x]; ring
  have hsq := Real.sq_sqrt (show 0 ≤ (target:ℝ) by positivity)
  have hs := Real.sqrt_nonneg (target:ℝ)
  apply realCut_nearest x k
  apply cut_real target d shift true k x hx h
  · intro j
    rw [hfactor]
    simp only [boundary,ite_true]
    have hm : 0 ≤ (midpoint j : ℝ) := by positivity
    constructor
    · intro hh
      have hh' : (midpoint j : ℝ)*(midpoint j : ℝ) < (target:ℝ) := by exact_mod_cast hh
      nlinarith
    · intro hh
      have hh' : (midpoint j : ℝ)*(midpoint j : ℝ) < (target:ℝ) := by nlinarith
      exact_mod_cast hh'
  · intro j
    rw [hfactor]
    simp only [boundary,ite_true]
    have hm : 0 ≤ (midpoint j : ℝ) := by positivity
    constructor
    · intro hh
      have hh' : (midpoint j : ℝ)*(midpoint j : ℝ) = (target:ℝ) := by exact_mod_cast hh
      nlinarith
    · intro hh
      have hh' : (midpoint j : ℝ)*(midpoint j : ℝ) = (target:ℝ) := by nlinarith
      exact_mod_cast hh'

/-- The selected finite index meets the original nearest-even definition. -/
theorem nearestExtended_finite (x : ℝ) (k : Nat) (h : nearestExtended x k) (hk : k < infinityIndex) :
    nearestEven x k := ⟨h.1,hk,h.2.2⟩

/-- The selected word, including its sign, encodes the nearest magnitude.
    When k is infinityIndex, the word is the signed infinity encoding. -/
def nearestPost (x : ℝ) (negative : Bool) (r : Option U64) : Prop :=
  match r with
  | none => False
  | some w => ∃ k, nearestExtended x k ∧ w.val = (if negative then flipped k else k)

theorem ratio_nearest_post (n p d shift : Nat) (negative : Bool) (r : Option U64)
    (hd : 0 < d) (h : signedSearchPost (n*2^(p+1)) d shift false negative r) :
    nearestPost ((n:ℝ)*2^p/((d:ℝ)*2^shift)) negative r := by
  cases r with
  | none => exact h
  | some w =>
    obtain ⟨k,hk,hw⟩ := h
    have hh := linear_cut_nearest (n*2^(p+1)) d shift k hd hk
    push_cast at hh
    rw [pow_succ] at hh
    have he : (n:ℝ)*(2^p*2)/(2*(d:ℝ)*2^shift) = (n:ℝ)*2^p/((d:ℝ)*2^shift) := by ring
    rw [he] at hh
    exact ⟨k,hh,hw⟩

theorem rounded_ratio_nearest (n : U128) (p : U32) (d : U128) (shift : U32) (negative : Bool)
    (hp : p.val ≤ 4090) (hv : valid d.val shift.val) :
    rounded_ratio_word n p d shift negative ⦃ r =>
      nearestPost ((n.val:ℝ)*2^p.val/((d.val:ℝ)*2^shift.val)) negative r ⦄ := by
  apply WP.spec_mono (rounded_ratio_word_spec n p d shift negative hp hv)
  intro r hr
  exact ratio_nearest_post _ _ _ _ _ _ hv.1 hr

theorem rounded_ratio_zero_denominator (n : U128) (p : U32) (d : U128) (shift : U32) (negative : Bool)
    (hd : d.val = 0) : rounded_ratio_word n p d shift negative ⦃ r => r = none ⦄ := by
  classical
  unfold rounded_ratio_word
  split
  · simp [WP.spec_ok]
  · have hp : p.val ≤ 4090 := by rename_i h; have hn : ¬ 4090 < p.val := h; omega
    apply WP.spec_bind (U32.add_spec (x:=p) (y:=1#u32) (by scalar_tac))
    intro i _
    apply WP.spec_bind (round_midpoints_spec n i d shift false)
    intro r hr
    have hv : ¬ valid d.val shift.val := by simp [valid,hd]
    rw [ite_eq_right hv] at hr
    subst r
    simp [WP.spec_ok]

/-- Magnitude of a finite input in min-subnormal units. -/
def scaledMagnitude (v : BinaryParts) : ℝ := (v.coefficient.val:ℝ)*2^v.power.val

def mulPost (a b : Nat) (r : Option U64) : Prop :=
  ∃ x, partsPost a x ∧ match x with
    | none => r = none
    | some x => ∃ y, partsPost b y ∧ match y with
      | none => r = none
      | some y => nearestPost (scaledMagnitude x*scaledMagnitude y/2^1074) (x.negative != y.negative) r

def divPost (a b : Nat) (r : Option U64) : Prop :=
  ∃ x, partsPost a x ∧ match x with
    | none => r = none
    | some x => ∃ y, partsPost b y ∧ match y with
      | none => r = none
      | some y => if y.coefficient.val = 0 then r = none else
          nearestPost (scaledMagnitude x*2^1074/scaledMagnitude y) (x.negative != y.negative) r

theorem rounded_mul_words_spec (a b : U64) : rounded_mul_words a b ⦃ r => mulPost a.val b.val r ⦄ := by
  unfold rounded_mul_words
  apply WP.spec_bind (binary_parts_spec a)
  intro x hx
  cases x with
  | none => simp only [WP.spec_ok,mulPost,divPost]; exact ⟨none,hx,True.intro⟩
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro y hy
    cases y with
    | none => simp only [WP.spec_ok,mulPost,divPost]; exact ⟨some x,hx,none,hy,True.intro⟩
    | some y =>
      obtain ⟨hxm,hxp,_⟩ := partsPost_valid _ _ hx
      obtain ⟨hym,hyp,_⟩ := partsPost_valid _ _ hy
      dsimp only
      apply WP.spec_bind (U128.mul_spec (x:=x.coefficient) (y:=y.coefficient) (by
        rw [U128.max_eq]
        have h := Nat.mul_le_mul hxm hym
        unfold mantissaMax at h
        omega))
      intro n hn
      apply WP.spec_bind (U32.add_spec (x:=x.power) (y:=y.power) (by scalar_tac))
      intro p hp
      have hp' : p.val ≤ 4090 := by omega
      have hv : valid (1#u128).val (1074#u32).val := by decide
      apply WP.spec_mono (rounded_ratio_nearest n p 1#u128 1074#u32 (x.negative != y.negative) hp' hv)
      intro r hr
      refine ⟨some x,hx,some y,hy,?_⟩
      have he : (n.val:ℝ)*2^p.val/(((1#u128).val:ℝ)*2^(1074#u32).val) = scaledMagnitude x*scaledMagnitude y/2^1074 := by
        rw [hn,hp]
        unfold scaledMagnitude
        simp [pow_add]
        ring
      rw [he] at hr
      exact hr

theorem rounded_div_words_spec (a b : U64) : rounded_div_words a b ⦃ r => divPost a.val b.val r ⦄ := by
  classical
  unfold rounded_div_words
  apply WP.spec_bind (binary_parts_spec a)
  intro x hx
  cases x with
  | none => simp only [WP.spec_ok,mulPost,divPost]; exact ⟨none,hx,True.intro⟩
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro y hy
    cases y with
    | none => simp only [WP.spec_ok,mulPost,divPost]; exact ⟨some x,hx,none,hy,True.intro⟩
    | some y =>
      obtain ⟨_,hxp,_⟩ := partsPost_valid _ _ hx
      obtain ⟨hym,hyp,_⟩ := partsPost_valid _ _ hy
      dsimp only
      apply WP.spec_bind (U32.add_spec (x:=x.power) (y:=1074#u32) (by scalar_tac))
      intro p hp
      have hpv : p.val = x.power.val+1074 := by scalar_tac
      by_cases hz : y.coefficient.val = 0
      · apply WP.spec_mono (rounded_ratio_zero_denominator x.coefficient p y.coefficient y.power (x.negative != y.negative) hz)
        intro r hr
        refine ⟨some x,hx,some y,hy,?_⟩
        simp [hz,hr]
      · have hv : valid y.coefficient.val y.power.val := ⟨by omega,hym,hyp⟩
        apply WP.spec_mono (rounded_ratio_nearest x.coefficient p y.coefficient y.power (x.negative != y.negative) (by omega) hv)
        intro r hr
        refine ⟨some x,hx,some y,hy,?_⟩
        have he : (x.coefficient.val:ℝ)*2^p.val/((y.coefficient.val:ℝ)*2^y.power.val) = scaledMagnitude x*2^1074/scaledMagnitude y := by
          rw [hpv,pow_add]
          unfold scaledMagnitude
          ring
        rw [he] at hr
        simp [hz,hr]

theorem sqrt_tail_spec (v : BinaryParts) (hv : validParts v) :
    (do let i ← v.power + 1076#u32
        let o ← round_midpoints v.coefficient i 1#u128 0#u32 true
        match o with
        | none => ok none
        | some w => if v.negative then do let z ← negate_word w; ok (some z) else ok o)
      ⦃ r => nearestPost (Real.sqrt (scaledMagnitude v*2^1074)) v.negative r ⦄ := by
  obtain ⟨_,hp,_⟩ := hv
  apply WP.spec_bind (U32.add_spec (x:=v.power) (y:=1076#u32) (by scalar_tac))
  intro p hpow
  have hpow' : p.val = v.power.val+1076 := by scalar_tac
  apply WP.spec_bind (round_midpoints_spec v.coefficient p 1#u128 0#u32 true)
  intro r hr
  have hvalid : valid (1#u128).val (0#u32).val := by decide
  rw [ite_eq_left hvalid] at hr
  cases r with
  | none => exact False.elim hr
  | some w =>
    have hcut : cut (v.coefficient.val*2^p.val) (1#u128).val (0#u32).val true w.val := hr
    have hh := squared_cut_nearest _ _ _ _ hcut
    push_cast at hh
    rw [hpow'] at hh
    have he : (v.coefficient.val:ℝ)*2^(v.power.val+1076) = (scaledMagnitude v*2^1074)*4 := by
      unfold scaledMagnitude
      rw [show (1076:Nat) = 1074+2 by decide,pow_add,pow_add]
      ring
    rw [he, Real.sqrt_mul (by unfold scaledMagnitude; positivity), show Real.sqrt (4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]] at hh
    rw [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    dsimp only
    split
    next hn =>
      apply WP.spec_bind (negate_word_spec w)
      intro res hres
      simp only [WP.spec_ok,nearestPost]
      exact ⟨w.val,hh,by simp [hn,hres]⟩
    next hn =>
      simp only [WP.spec_ok,nearestPost]
      exact ⟨w.val,hh,by simp [hn]⟩

def sqrtPost (a : Nat) (r : Option U64) : Prop :=
  ∃ x, partsPost a x ∧ match x with
    | none => r = none
    | some x => if x.negative = true ∧ x.coefficient.val ≠ 0 then r = none else
        nearestPost (Real.sqrt (scaledMagnitude x*2^1074)) x.negative r

theorem rounded_sqrt_words_spec (a : U64) : rounded_sqrt_words a ⦃ r => sqrtPost a.val r ⦄ := by
  classical
  unfold rounded_sqrt_words
  apply WP.spec_bind (binary_parts_spec a)
  intro x hx
  cases x with
  | none => simp only [WP.spec_ok,sqrtPost]; exact ⟨none,hx,True.intro⟩
  | some x =>
    dsimp only
    have hv := partsPost_valid _ _ hx
    split
    next hn =>
      split
      next h =>
        have hz : x.coefficient.val ≠ 0 := by simpa using h
        simp only [WP.spec_ok,sqrtPost]
        exact ⟨some x,hx,by simp [hn,hz]⟩
      next h =>
        have hz : x.coefficient.val = 0 := by simpa using h
        have ht := sqrt_tail_spec x hv
        simp only [hn,ite_true] at ht
        apply WP.spec_mono ht
        intro r hr
        refine ⟨some x,hx,?_⟩
        change (if x.negative = true ∧ x.coefficient.val ≠ 0 then r = none else nearestPost _ x.negative r)
        rw [ite_eq_right (by simp [hz]),hn]
        exact hr
    next hn =>
      have ht := sqrt_tail_spec x hv
      simp only [hn,ite_false] at ht
      apply WP.spec_mono ht
      intro r hr
      refine ⟨some x,hx,?_⟩
      change (if x.negative = true ∧ x.coefficient.val ≠ 0 then r = none else nearestPost _ x.negative r)
      rw [ite_eq_right (by simp [hn])]
      have hn' : x.negative = false := Bool.eq_false_iff.mpr hn
      rw [hn']
      exact hr

def scaledSigned (v : BinaryParts) : ℝ := (signedScaled v : ℝ)

theorem scaledSigned_abs (v : BinaryParts) : |scaledSigned v| = scaledMagnitude v := by
  unfold scaledSigned scaledMagnitude signedScaled signedCoeff
  cases h : v.negative <;> simp [h,Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ (v.coefficient.val:ℝ)*2^v.power.val by positivity)]

theorem scaledSigned_sum (x y z : BinaryParts) (h : sumPost x y (some z)) :
    scaledSigned z = scaledSigned x+scaledSigned y := by
  unfold scaledSigned
  rw [h.1,Int.cast_add]

def sumRoundedPost (x y : BinaryParts) (shift : Nat) (r : Option U64) : Prop :=
  ∃ z, sumPost x y z ∧ match z with
    | none => r = none
    | some z => nearestPost (|scaledSigned x+scaledSigned y|/2^shift) z.negative r

theorem sum_round_tail_spec (x y : BinaryParts) (shift : U32)
    (hx : x.power.val ≤ 4090) (hy : y.power.val ≤ 4090) (hs : shift.val ≤ 2045) :
    (do let s ← sum_binary_parts x y
        match s with
        | none => ok none
        | some z => rounded_ratio_word z.coefficient z.power 1#u128 shift z.negative)
    ⦃ r => sumRoundedPost x y shift.val r ⦄ := by
  apply WP.spec_bind (sum_binary_parts_spec x y)
  intro z hz
  cases z with
  | none => simp only [WP.spec_ok,sumRoundedPost]; exact ⟨none,hz,True.intro⟩
  | some z =>
    dsimp only
    have hp : z.power.val ≤ 4090 := le_trans hz.2.1 (max_le hx hy)
    have hv : valid (1#u128).val shift.val := ⟨by decide,by decide,hs⟩
    apply WP.spec_mono (rounded_ratio_nearest z.coefficient z.power 1#u128 shift z.negative hp hv)
    intro r hr
    refine ⟨some z,hz,?_⟩
    change nearestPost (|scaledSigned x+scaledSigned y|/2^shift.val) z.negative r
    rw [← scaledSigned_sum x y z hz,scaledSigned_abs]
    simpa [scaledMagnitude] using hr

def addPost (a b : Nat) (r : Option U64) : Prop :=
  ∃ x, partsPost a x ∧ match x with
    | none => r = none
    | some x => ∃ y, partsPost b y ∧ match y with
      | none => r = none
      | some y => sumRoundedPost x y 0 r

theorem rounded_add_words_spec (a b : U64) : rounded_add_words a b ⦃ r => addPost a.val b.val r ⦄ := by
  unfold rounded_add_words
  apply WP.spec_bind (binary_parts_spec a)
  intro x hx
  cases x with
  | none => simp only [WP.spec_ok,addPost]; exact ⟨none,hx,True.intro⟩
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro y hy
    cases y with
    | none => simp only [WP.spec_ok,addPost]; exact ⟨some x,hx,none,hy,True.intro⟩
    | some y =>
      obtain ⟨_,hxp,_⟩ := partsPost_valid _ _ hx
      obtain ⟨_,hyp,_⟩ := partsPost_valid _ _ hy
      dsimp only
      apply WP.spec_mono (sum_round_tail_spec x y 0#u32 (by omega) (by omega) (by decide))
      intro r hr
      exact ⟨some x,hx,some y,hy,hr⟩

theorem rounded_sub_words_spec (a b : U64) : rounded_sub_words a b ⦃ r => addPost a.val (flipped b.val) r ⦄ := by
  unfold rounded_sub_words
  apply WP.spec_bind (negate_word_spec b)
  intro w hw
  apply WP.spec_mono (rounded_add_words_spec a w)
  intro r hr
  rwa [hw] at hr

/-- The FMA specification retains an exact product and a separately scaled
    addend. There is only one call to the rounding policy, after their sum. -/
def fmaPost (a b c : Nat) (r : Option U64) : Prop :=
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
            addend.power.val = z.power.val+1074 ∧ sumRoundedPost prod addend 1074 r

theorem rounded_fma_words_spec (a b c : U64) : rounded_fma_words a b c ⦃ r => fmaPost a.val b.val c.val r ⦄ := by
  unfold rounded_fma_words
  apply WP.spec_bind (binary_parts_spec a)
  intro x hx
  cases x with
  | none => simp only [WP.spec_ok,fmaPost]; exact ⟨none,hx,True.intro⟩
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro y hy
    cases y with
    | none => simp only [WP.spec_ok,fmaPost]; exact ⟨some x,hx,none,hy,True.intro⟩
    | some y =>
      dsimp only
      apply WP.spec_bind (binary_parts_spec c)
      intro z hz
      cases z with
      | none => simp only [WP.spec_ok,fmaPost]; exact ⟨some x,hx,some y,hy,none,hz,True.intro⟩
      | some z =>
        obtain ⟨hxm,hxp,_⟩ := partsPost_valid _ _ hx
        obtain ⟨hym,hyp,_⟩ := partsPost_valid _ _ hy
        obtain ⟨_,hzp,_⟩ := partsPost_valid _ _ hz
        dsimp only
        apply WP.spec_bind (U128.mul_spec (x:=x.coefficient) (y:=y.coefficient) (by
          rw [U128.max_eq]
          have h := Nat.mul_le_mul hxm hym
          unfold mantissaMax at h
          omega))
        intro n hn
        apply WP.spec_bind (U32.add_spec (x:=x.power) (y:=y.power) (by scalar_tac))
        intro p hp
        apply WP.spec_bind (U32.add_spec (x:=z.power) (y:=1074#u32) (by scalar_tac))
        intro q hq
        let prod : BinaryParts := ⟨x.negative != y.negative,n,p⟩
        let addend : BinaryParts := {z with power := q}
        have hp' : prod.power.val ≤ 4090 := by dsimp [prod]; omega
        have hq' : addend.power.val ≤ 4090 := by dsimp [addend]; scalar_tac
        apply WP.spec_mono (sum_round_tail_spec prod addend 1074#u32 hp' hq' (by decide))
        intro r hr
        refine ⟨some x,hx,some y,hy,some z,hz,prod,addend,rfl,hn,hp,rfl,rfl,?_,hr⟩
        dsimp [addend]
        scalar_tac

theorem fma_exact_target (x y z prod addend : BinaryParts)
    (hpn : prod.negative = (x.negative != y.negative))
    (hpc : prod.coefficient.val = x.coefficient.val*y.coefficient.val)
    (hpp : prod.power.val = x.power.val+y.power.val)
    (han : addend.negative = z.negative) (hac : addend.coefficient = z.coefficient)
    (hap : addend.power.val = z.power.val+1074) :
    (scaledSigned prod+scaledSigned addend)/2^1074 =
      scaledSigned x*scaledSigned y/2^1074 + scaledSigned z := by
  unfold scaledSigned signedScaled
  rw [hpn,hpc,hpp,han,hac,hap,pow_add,pow_add]
  rw [signedCoeff_mul (x.negative != y.negative) (x.coefficient.val*y.coefficient.val),signedCoeff_product]
  simp only [signedCoeff_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  push_cast
  ring

end AxiomADResearch.NativeRoundedArithmeticProof
