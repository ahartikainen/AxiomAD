import NativeExtremaPreparationProof

namespace AxiomAD.L4Campaign.Closure09
open AxiomAD.L4Campaign.FiniteKeyReference
set_option autoImplicit false

theorem canonical_zero : canonicalNat 0 = 0 := by decide
theorem canonical_negative_zero : canonicalNat 9223372036854775808 = 0 := by decide

theorem canonical_other (w : Nat) (h : w ≠ 9223372036854775808) :
    canonicalNat w = w := by simp [canonicalNat,h]

theorem canonical_idempotent (w : Nat) : canonicalNat (canonicalNat w) = canonicalNat w := by
  by_cases h : w = 9223372036854775808 <;> simp [canonicalNat,h]

theorem canonical_word_bound (w : Nat) (h : w ≤ 18446744073709551615) :
    canonicalNat w ≤ 18446744073709551615 := by
  unfold canonicalNat
  split <;> omega

theorem key_positive_policy (w : Nat) (h : w < 9223372036854775808) :
    keyNat w = w + 9223372036854775808 := by
  have hn : w ≠ 9223372036854775808 := by omega
  simp [keyNat,canonicalNat,hn,h]

theorem key_negative_policy (w : Nat) (h : 9223372036854775808 < w) :
    keyNat w = 18446744073709551615-w := by
  have hn : w ≠ 9223372036854775808 := by omega
  have hl : ¬ w < 9223372036854775808 := by omega
  simp [keyNat,canonicalNat,hn,hl]

theorem key_word_bound (w : Nat) : keyNat w ≤ 18446744073709551615 := by
  unfold keyNat
  split <;> omega

theorem key_same_positive_order (a b : Nat) (hb : b < 9223372036854775808) (h : a < b) :
    keyNat a < keyNat b := by
  rw [key_positive_policy a (by omega), key_positive_policy b hb]
  omega

theorem key_same_negative_order (a b : Nat) (ha : 9223372036854775808 < a)
    (hb : b ≤ 18446744073709551615) (h : a < b) : keyNat b < keyNat a := by
  rw [key_negative_policy a ha,key_negative_policy b (by omega)]
  omega

theorem key_negative_before_positive (a b : Nat) (ha : 9223372036854775808 < a)
    (hb : b < 9223372036854775808) : keyNat a < keyNat b := by
  rw [key_negative_policy a ha,key_positive_policy b hb]
  omega

theorem key_nonfinite_reject (w : Nat) (maximum : Bool)
    (h : w / 4503599627370496 % 2048 = 2047) :
    finiteKeyRef w maximum = none := by simp [finiteKeyRef,h]

theorem key_finite_minimum (w : Nat) (h : w / 4503599627370496 % 2048 ≠ 2047) :
    finiteKeyRef w false = some (keyNat w) := by simp [finiteKeyRef,h]

theorem key_finite_maximum (w : Nat) (h : w / 4503599627370496 % 2048 ≠ 2047) :
    finiteKeyRef w true = some (18446744073709551615-keyNat w) := by simp [finiteKeyRef,h]

theorem key_reverse_involution (w : Nat) :
    18446744073709551615-(18446744073709551615-keyNat w) = keyNat w := by
  have h := key_word_bound w
  omega

theorem key_mode_validity (w : Nat) :
    (finiteKeyRef w false).isSome = (finiteKeyRef w true).isSome := by
  unfold finiteKeyRef
  split <;> rfl

theorem key_positive_infinity (maximum : Bool) :
    finiteKeyRef 9218868437227405312 maximum = none := by cases maximum <;> decide

theorem key_negative_infinity (maximum : Bool) :
    finiteKeyRef 18442240474082181120 maximum = none := by cases maximum <;> decide

theorem key_quiet_nan (maximum : Bool) :
    finiteKeyRef 9221120237041090560 maximum = none := by cases maximum <;> decide

theorem key_negative_quiet_nan (maximum : Bool) :
    finiteKeyRef 18444492273895866368 maximum = none := by cases maximum <;> decide

end AxiomAD.L4Campaign.Closure09
