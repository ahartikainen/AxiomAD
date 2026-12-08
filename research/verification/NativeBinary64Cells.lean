import NativeBinary64Scale

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeBinary64Cells
open native_guards NativeBinary64Scale

def fractionUnit : Nat := 4503599627370496
def mantissaMax : Nat := 9007199254740991

def partsPost (word : Nat) (r : Option BinaryParts) : Prop :=
  let e := word / fractionUnit % 2048
  let f := word % fractionUnit
  match r with
  | none => e = 2047
  | some v => e ≠ 2047 ∧ v.negative = decide (9223372036854775808 ≤ word) ∧
      v.coefficient.val = (if e = 0 then f else fractionUnit+f) ∧
      v.power.val = e-1

theorem binary_parts_spec (w : U64) : binary_parts w ⦃ r => partsPost w.val r ⦄ := by
  unfold binary_parts
  step as ⟨i,hi⟩
  step as ⟨j,hj⟩
  have hj' : j.val = w.val / fractionUnit % 2048 := by simpa [hi,fractionUnit] using hj
  have hjb : j.val < 2048 := by rw [hj']; exact Nat.mod_lt _ (by decide)
  apply WP.spec_bind (UScalar.cast_inBounds_spec .U32 j (by scalar_tac))
  intro e he
  have he' : e.val = w.val / fractionUnit % 2048 := he.trans hj'
  split
  next h =>
    have heq : e.val = 2047 := by simpa using congrArg (fun x : U32 => x.val) h
    simp [partsPost,← he',heq]
  next h =>
    have hne : e.val ≠ 2047 := by intro hh; apply h; apply UScalar.eq_of_val_eq; simpa using hh
    step as ⟨f,hf⟩
    have hf' : f.val = w.val % fractionUnit := by simpa [fractionUnit] using hf
    have hfb : f.val < fractionUnit := by rw [hf']; exact Nat.mod_lt _ (by decide)
    apply WP.spec_bind (UScalar.cast_inBounds_spec .U128 f (by scalar_tac))
    intro m hm
    have hm' : m.val = w.val % fractionUnit := hm.trans hf'
    have hmb : m.val < 4503599627370496 := by simpa [fractionUnit,hm] using hfb
    split
    next hz =>
      have hz' : e.val = 0 := by simpa using congrArg (fun x : U32 => x.val) hz
      simp [partsPost,← he',hz',hm',UScalar.le_equiv]
    next hz =>
      have hz' : e.val ≠ 0 := by intro hh; apply hz; apply UScalar.eq_of_val_eq; simpa using hh
      apply WP.spec_bind (U128.add_spec (x:=4503599627370496#u128) (y:=m) (by scalar_tac))
      intro v hv
      apply WP.spec_bind (U32.sub_spec (x:=e) (y:=1#u32) (by scalar_tac))
      intro p hp
      simp only [WP.spec_ok,partsPost]
      rw [← he']
      simp [hne,hz',hv,hm',hp.1,fractionUnit,UScalar.le_equiv]

def validParts (v : BinaryParts) : Prop :=
  v.coefficient.val ≤ mantissaMax ∧ v.power.val ≤ 2045 ∧
  (v.power.val ≠ 0 → fractionUnit ≤ v.coefficient.val)

theorem partsPost_valid (w : Nat) (v : BinaryParts) (h : partsPost w (some v)) : validParts v := by
  simp only [partsPost] at h
  have hf : w % fractionUnit < fractionUnit := Nat.mod_lt _ (by decide)
  have he : w / fractionUnit % 2048 < 2048 := Nat.mod_lt _ (by decide)
  obtain ⟨hne,_,hc,hp⟩ := h
  unfold validParts mantissaMax fractionUnit at *
  by_cases hz : w / 4503599627370496 % 2048 = 0 <;> simp [hz] at hc <;> omega

theorem binary_parts_bounds (w : U64) : binary_parts w ⦃ r => ∀ v, r = some v → validParts v ⦄ := by
  apply WP.spec_mono (binary_parts_spec w)
  intro r h v hv
  subst r
  exact partsPost_valid w.val v h

def lowerCell (m p : Nat) : Nat :=
  if m = 0 then 0 else if p ≠ 0 ∧ m = fractionUnit then 4*m-1 else 4*m-2

def upperCell (m : Nat) : Nat := 4*m+2

def cellPost (m p : Nat) (r : U128 × U128 × Bool) : Prop :=
  r.1.val = lowerCell m p ∧ r.2.1.val = upperCell m ∧ r.2.2 = decide (m % 2 = 0)

/-- The actual midpoint coefficients, with tie parity and the asymmetric
    lower cell at normal powers of two. -/
theorem rounding_cell_spec (m : U128) (p : U32) (hm : m.val ≤ mantissaMax) :
    rounding_cell m p ⦃ r => cellPost m.val p.val r ⦄ := by
  have hm' : m.val ≤ 9007199254740991 := hm
  unfold rounding_cell
  apply WP.spec_bind (U128.mul_spec (x:=4#u128) (y:=m) (by scalar_tac))
  intro center hc
  have hc' : center.val = 4*m.val := by simpa using hc
  have hl : (if m = 0#u128 then ok 0#u128 else
        if p != 0#u32 then
          if m = 4503599627370496#u128 then center - 1#u128 else center - 2#u128
        else center - 2#u128) ⦃ l => l.val = lowerCell m.val p.val ⦄ := by
    split
    next hz => simp [lowerCell,show m.val = 0 by simpa using congrArg (fun x : U128 => x.val) hz]
    next hz =>
      have hm0 : m.val ≠ 0 := by intro hh; apply hz; apply UScalar.eq_of_val_eq; simpa using hh
      split
      next hp =>
        have hp' : p.val ≠ 0 := by simpa using hp
        split
        next he =>
          have he' : m.val = fractionUnit := by simpa [fractionUnit] using congrArg (fun x : U128 => x.val) he
          apply WP.spec_mono (U128.sub_spec (x:=center) (y:=1#u128) (by scalar_tac))
          intro r hr
          simp [lowerCell,hp',he',hr.1,hc',fractionUnit]
        next he =>
          have he' : m.val ≠ fractionUnit := by intro hh; apply he; apply UScalar.eq_of_val_eq; simpa [fractionUnit] using hh
          apply WP.spec_mono (U128.sub_spec (x:=center) (y:=2#u128) (by scalar_tac))
          intro r hr
          simp [lowerCell,hm0,hp',he',hr.1,hc']
      next hp =>
        have hp' : p.val = 0 := by simpa using hp
        apply WP.spec_mono (U128.sub_spec (x:=center) (y:=2#u128) (by scalar_tac))
        intro r hr
        simp [lowerCell,hm0,hp',hr.1,hc']
  apply WP.spec_bind hl
  intro lo hlo
  apply WP.spec_bind (U128.add_spec (x:=center) (y:=2#u128) (by scalar_tac))
  intro hi hhi
  step as ⟨parity,hparity⟩
  have hp0 : parity = 0#u128 ↔ m.val % 2 = 0 := by
    constructor
    · intro h; rw [← hparity,h]; decide
    · intro h; apply UScalar.eq_of_val_eq; rw [hparity,h]; decide
  simp [cellPost,hlo,hhi,hc',upperCell,hp0]

theorem lower_le_upper (m p : Nat) : lowerCell m p ≤ upperCell m := by
  unfold lowerCell upperCell
  split <;> simp_all; split <;> omega

abbrev between (n lo hi : Nat) (even : Bool) : Prop :=
  (lo < n ∨ (even = true ∧ lo = n)) ∧ (n < hi ∨ (even = true ∧ n = hi))

/-- Tie-aware exact comparison of arbitrary scaled integer midpoints. -/
theorem check_scaled_interval_spec (n : U128) (p : U32) (lo hi : U128) (q : U32) (even : Bool) :
    check_scaled_interval n p lo hi q even ⦃ r => r = decide (between (n.val*2^p.val) (lo.val*2^q.val) (hi.val*2^q.val) even) ⦄ := by
  unfold check_scaled_interval
  apply WP.spec_bind (compare_scaled_spec n p lo q)
  intro l hl
  apply WP.spec_bind (compare_scaled_spec n p hi q)
  intro h hh
  have l1 : l = 1#u8 ↔ lo.val*2^q.val = n.val*2^p.val := by
    constructor
    · intro he; exact ((compareCode_eq _ _).mp (by rw [← hl,he]; decide)).symm
    · intro he; apply UScalar.eq_of_val_eq; rw [hl,(compareCode_eq _ _).mpr he.symm]; decide
  have l2 : l = 2#u8 ↔ lo.val*2^q.val < n.val*2^p.val := by
    constructor
    · intro he; exact (compareCode_gt _ _).mp (by rw [← hl,he]; decide)
    · intro he; apply UScalar.eq_of_val_eq; rw [hl,(compareCode_gt _ _).mpr he]; decide
  have h0 : h = 0#u8 ↔ n.val*2^p.val < hi.val*2^q.val := by
    constructor
    · intro he; exact (compareCode_lt _ _).mp (by rw [← hh,he]; decide)
    · intro he; apply UScalar.eq_of_val_eq; rw [hh,(compareCode_lt _ _).mpr he]; decide
  have h1 : h = 1#u8 ↔ n.val*2^p.val = hi.val*2^q.val := by
    constructor
    · intro he; exact (compareCode_eq _ _).mp (by rw [← hh,he]; decide)
    · intro he; apply UScalar.eq_of_val_eq; rw [hh,(compareCode_eq _ _).mpr he]; decide
  have heq : decide (between (n.val*2^p.val) (lo.val*2^q.val) (hi.val*2^q.val) even) =
      decide ((l = 2#u8 ∨ (even = true ∧ l = 1#u8)) ∧ (h = 0#u8 ∨ (even = true ∧ h = 1#u8))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,between,← l1,← l2,← h0,← h1]
  rw [heq]
  cases even <;> by_cases a : l = 2#u8 <;> by_cases b : l = 1#u8 <;>
    by_cases c : h = 0#u8 <;> by_cases d : h = 1#u8 <;> simp [a,b,c,d]

abbrev ratioSpec (n p d m q power : Nat) : Prop :=
  0 < d ∧ d ≤ mantissaMax ∧ m ≤ mantissaMax ∧
  between (n*2^p) (lowerCell m power*d*2^q) (upperCell m*d*2^q) (decide (m % 2 = 0))

private theorem endpointBound (m p : Nat) (hm : m ≤ mantissaMax) :
    lowerCell m p ≤ 36028797018963966 ∧ upperCell m ≤ 36028797018963966 := by
  have h := lower_le_upper m p
  unfold upperCell mantissaMax at *
  omega

private theorem endpointProductBound (a b : Nat) (ha : a ≤ 36028797018963966)
    (hb : b ≤ 36028797018963966) : a*b ≤ U128.max := by
  have h := Nat.mul_le_mul ha hb
  exact Nat.le_trans h (by rw [U128.max_eq]; decide)

/-- No machine floating-point operation enters this exact rational-cell test. -/
theorem check_ratio_cell_spec (n : U128) (p : U32) (d m : U128) (q power : U32) :
    check_ratio_cell n p d m q power ⦃ r => r = decide (ratioSpec n.val p.val d.val m.val q.val power.val) ⦄ := by
  unfold check_ratio_cell
  split
  next h => simp [ratioSpec,show d.val = 0 by simpa using congrArg (fun x : U128 => x.val) h]
  next h =>
    have hd : 0 < d.val := by
      apply Nat.pos_of_ne_zero
      intro he; apply h; apply UScalar.eq_of_val_eq; simpa using he
    split
    next hbig =>
      have hb : ¬ d.val ≤ mantissaMax := by
        have hh : mantissaMax < d.val := hbig
        omega
      simp [ratioSpec,hb]
    next hbig =>
      have hb : d.val ≤ mantissaMax := Nat.le_of_not_gt (show ¬ mantissaMax < d.val from hbig)
      split
      next hmb =>
        have hm : ¬ m.val ≤ mantissaMax := by
          have hh : mantissaMax < m.val := hmb
          omega
        simp [ratioSpec,hm]
      next hmb =>
        have hm : m.val ≤ mantissaMax := Nat.le_of_not_gt (show ¬ mantissaMax < m.val from hmb)
        apply WP.spec_bind (rounding_cell_spec m power hm)
        rintro ⟨lo,hi,even⟩ hc
        obtain ⟨hl,hh,he⟩ := hc
        dsimp only at hl hh he
        have hbound := endpointBound m.val power.val hm
        have hd' : d.val ≤ 36028797018963966 := by unfold mantissaMax at hb; omega
        apply WP.spec_bind (U128.mul_spec (x:=lo) (y:=d) (endpointProductBound _ _ (by rw [hl]; exact hbound.1) hd'))
        intro l hL
        apply WP.spec_bind (U128.mul_spec (x:=hi) (y:=d) (endpointProductBound _ _ (by rw [hh]; exact hbound.2) hd'))
        intro u hU
        apply WP.spec_mono (check_scaled_interval_spec n p l u q even)
        intro r hr
        rw [hr,hL,hU,hl,hh,he]
        simp [ratioSpec,hd,hb,hm]

abbrev rootSpec (n p m power : Nat) : Prop :=
  m ≤ mantissaMax ∧ power ≤ 2045 ∧
  between (n*2^p) (lowerCell m power*lowerCell m power*2^(2*power))
    (upperCell m*upperCell m*2^(2*power)) (decide (m % 2 = 0))

/-- Squared midpoint test, before taking any square root. -/
theorem check_root_cell_spec (n : U128) (p : U32) (m : U128) (power : U32) :
    check_root_cell n p m power ⦃ r => r = decide (rootSpec n.val p.val m.val power.val) ⦄ := by
  unfold check_root_cell
  split
  next h =>
    have hm : ¬ m.val ≤ mantissaMax := by have hh : mantissaMax < m.val := h; omega
    simp [rootSpec,hm]
  next h =>
    have hm : m.val ≤ mantissaMax := Nat.le_of_not_gt (show ¬ mantissaMax < m.val from h)
    split
    next hp =>
      have hb : ¬ power.val ≤ 2045 := by have hh : 2045 < power.val := hp; omega
      simp [rootSpec,hb]
    next hp =>
      have hb : power.val ≤ 2045 := Nat.le_of_not_gt (show ¬ 2045 < power.val from hp)
      apply WP.spec_bind (rounding_cell_spec m power hm)
      rintro ⟨lo,hi,even⟩ hc
      obtain ⟨hl,hh,he⟩ := hc
      dsimp only at hl hh he
      have hbound := endpointBound m.val power.val hm
      have hL : lo.val ≤ 36028797018963966 := hl ▸ hbound.1
      have hU : hi.val ≤ 36028797018963966 := hh ▸ hbound.2
      apply WP.spec_bind (U128.mul_spec (x:=lo) (y:=lo) (endpointProductBound _ _ hL hL))
      intro l hll
      apply WP.spec_bind (U128.mul_spec (x:=hi) (y:=hi) (endpointProductBound _ _ hU hU))
      intro u huu
      apply WP.spec_bind (U32.mul_spec (x:=2#u32) (y:=power) (by scalar_tac))
      intro q hq
      have hq' : q.val = 2*power.val := by simpa using hq
      apply WP.spec_mono (check_scaled_interval_spec n p l u q even)
      intro r hr
      rw [hr,hll,huu,hq',hl,hh,he]
      simp [rootSpec,hm,hb]

end AxiomADResearch.NativeBinary64Cells
