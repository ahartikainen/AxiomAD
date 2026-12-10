import Init.Data.BitVec.Lemmas
import Lean.Elab.Tactic.Omega

/-! Independent, bit-exact reference for the finite binary64 endpoint operations.
No host floating-point operations or native evaluation are used in these proofs. -/
namespace AxiomADResearch.RoundedWordOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

abbrev Word := BitVec 64

def sign : Nat := 9223372036854775808
def infinity : Nat := 9218868437227405312
def modulus : Nat := 18446744073709551616

abbrev finiteNat (n : Nat) : Prop := n % sign < infinity

def magnitudeIndex (w : Word) : Nat := w.toNat % sign

def negative (w : Word) : Prop := sign ≤ w.toNat

abbrev finite (w : Word) : Prop := finiteNat w.toNat

/-- Integer rank of the finite real value on the ordered magnitude lattice.
The two zero encodings have the same rank. -/
def rankNat (n : Nat) : Int := if n < sign then (n : Int) else (sign : Int) - (n : Int)

abbrev rank (w : Word) : Int := rankNat w.toNat

/-- Bit-level mirror of the Rust ordering key, including its zero tie-break. -/
def orderKey (w : Word) : Word :=
  if (w &&& 0x8000000000000000#64) ≠ 0#64 then ~~~w else w ||| 0x8000000000000000#64

theorem sign_mask_nat (n : Nat) (hn : n < modulus) :
    n &&& 9223372036854775808 = if n < sign then 0 else sign := by
  have hm := Nat.and_mod_two_pow (a := n) (b := 9223372036854775808) (n := 63)
  have hd := Nat.and_div_two_pow (a := n) (b := 9223372036854775808) (n := 63)
  change (n &&& 9223372036854775808) % 9223372036854775808 = (n % 9223372036854775808) &&& 0 at hm
  change (n &&& 9223372036854775808) / 9223372036854775808 = (n / 9223372036854775808) &&& 1 at hd
  rw [Nat.and_zero] at hm
  rw [Nat.and_one_is_mod] at hd
  unfold modulus at hn
  unfold sign
  split <;> omega

theorem sign_mask (w : Word) : (w &&& 0x8000000000000000#64 ≠ 0#64) ↔ negative w := by
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and]
  change ¬ (w.toNat &&& 9223372036854775808) = 0 ↔ sign ≤ w.toNat
  rw [sign_mask_nat w.toNat w.isLt]
  unfold sign
  split <;> omega

theorem magnitude_mask (w : Word) : (w &&& 0x7fffffffffffffff#64).toNat = magnitudeIndex w := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 63

theorem order_key_nat (w : Word) : (orderKey w).toNat =
    if w.toNat < sign then w.toNat + sign else modulus - 1 - w.toNat := by
  unfold orderKey
  by_cases h : w.toNat < sign
  · have hn : ¬ (w &&& 0x8000000000000000#64 ≠ 0#64) := by rw [sign_mask]; unfold negative; omega
    rw [ite_eq_right hn, ite_eq_left h, BitVec.toNat_or]
    exact Nat.or_two_pow_eq_add_of_lt (n := 63) h
  · have hp : w &&& 0x8000000000000000#64 ≠ 0#64 := by rw [sign_mask]; unfold negative; omega
    rw [ite_eq_left hp, ite_eq_right h, BitVec.toNat_not]
    rfl

/-- The order key refines the signed magnitude ordering, except that it
chooses a deterministic order between the two equal zeros. -/
theorem order_key_sound (a b : Word) (h : orderKey a ≤ orderKey b) : rank a ≤ rank b := by
  rw [BitVec.le_def, order_key_nat, order_key_nat] at h
  simp only [rank,rankNat,sign,modulus] at *
  have ha := a.isLt
  have hb := b.isLt
  change a.toNat < 18446744073709551616 at ha
  change b.toNat < 18446744073709551616 at hb
  by_cases ha' : a.toNat < 9223372036854775808 <;> by_cases hb' : b.toNat < 9223372036854775808 <;> simp only [ha',hb',ite_true,ite_false] at h ⊢ <;> omega

theorem order_key_strict (a b : Word) (h : rank a < rank b) : orderKey a < orderKey b := by
  rw [BitVec.lt_def, order_key_nat, order_key_nat]
  simp only [rank,rankNat,sign,modulus] at *
  have ha := a.isLt
  have hb := b.isLt
  change a.toNat < 18446744073709551616 at ha
  change b.toNat < 18446744073709551616 at hb
  by_cases ha' : a.toNat < 9223372036854775808 <;> by_cases hb' : b.toNat < 9223372036854775808 <;> simp only [ha',hb',ite_true,ite_false] at h ⊢ <;> omega

def minWord (a b : Word) : Word := if orderKey a ≤ orderKey b then a else b
def maxWord (a b : Word) : Word := if orderKey a ≥ orderKey b then a else b

theorem min_rank (a b : Word) : rank (minWord a b) ≤ rank a ∧ rank (minWord a b) ≤ rank b := by
  unfold minWord
  split
  next h => exact ⟨Int.le_refl _, order_key_sound _ _ h⟩
  next h => exact ⟨order_key_sound _ _ (by rw [BitVec.le_def] at *; omega), Int.le_refl _⟩

theorem max_rank (a b : Word) : rank a ≤ rank (maxWord a b) ∧ rank b ≤ rank (maxWord a b) := by
  unfold maxWord
  split
  next h => exact ⟨Int.le_refl _, order_key_sound _ _ h⟩
  next h => exact ⟨order_key_sound _ _ (by change ¬ orderKey b ≤ orderKey a at h; rw [BitVec.le_def] at h ⊢; omega), Int.le_refl _⟩

/-- Complete raw-word neighbour policies, independent of Rust's bitwise
    implementation. Inward steps from a finite extreme are accepted. Outward
    steps into infinity, and all NaN/infinity inputs, are rejected. -/
def downIndex (n : Nat) : Option Nat :=
  if finiteNat n then
    if n % sign = 0 then some (sign+1)
    else if sign ≤ n then
      if finiteNat (n+1) then some (n+1) else none
    else some (n-1)
  else none

def upIndex (n : Nat) : Option Nat :=
  if finiteNat n then
    if n % sign = 0 then some 1
    else if sign ≤ n then some (n-1)
    else if finiteNat (n+1) then some (n+1) else none
  else none

theorem down_none (n : Nat) (hn : n < modulus) :
    downIndex n = none ↔ ¬ finiteNat n ∨ rankNat n = -(infinity : Int)+1 := by
  by_cases hf : finiteNat n <;> by_cases hz : n % sign=0 <;>
    by_cases hs : n<sign <;> by_cases hu : finiteNat (n+1)
  all_goals have hs' : sign≤n ↔ ¬n<sign := by omega
  all_goals simp [downIndex, rankNat,hf,hz,hs,hs',hu] <;>
    simp only [finiteNat,sign,infinity,modulus] at * <;> omega

theorem up_none (n : Nat) (hn : n < modulus) :
    upIndex n = none ↔ ¬ finiteNat n ∨ rankNat n = (infinity : Int)-1 := by
  by_cases hf : finiteNat n <;> by_cases hz : n % sign=0 <;>
    by_cases hs : n<sign <;> by_cases hu : finiteNat (n+1)
  all_goals have hs' : sign≤n ↔ ¬n<sign := by omega
  all_goals simp [upIndex, rankNat,hf,hz,hs,hs',hu] <;>
    simp only [finiteNat,sign,infinity,modulus] at * <;> omega

theorem down_adjacent (n q : Nat) (hn : n < modulus) (h : downIndex n = some q) :
    q < modulus ∧ finiteNat n ∧ finiteNat q ∧ rankNat q = rankNat n - 1 := by
  by_cases hf : finiteNat n <;> by_cases hz : n % sign=0 <;>
    by_cases hs : n<sign <;> by_cases hu : finiteNat (n+1)
  all_goals have hs' : sign≤n ↔ ¬n<sign := by omega
  all_goals simp [downIndex,hf,hz,hs,hs',hu] at h
  all_goals simp only [rankNat,finiteNat,sign,infinity,modulus] at *
  all_goals (try split) <;> (try split) <;> omega

theorem up_adjacent (n q : Nat) (hn : n < modulus) (h : upIndex n = some q) :
    q < modulus ∧ finiteNat n ∧ finiteNat q ∧ rankNat q = rankNat n + 1 := by
  by_cases hf : finiteNat n <;> by_cases hz : n % sign=0 <;>
    by_cases hs : n<sign <;> by_cases hu : finiteNat (n+1)
  all_goals have hs' : sign≤n ↔ ¬n<sign := by omega
  all_goals simp [upIndex,hf,hz,hs,hs',hu] at h
  all_goals simp only [rankNat,finiteNat,sign,infinity,modulus] at *
  all_goals (try split) <;> (try split) <;> omega

end AxiomADResearch.RoundedWordOrder
