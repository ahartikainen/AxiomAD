import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace AxiomADResearch.Binary64Certificate

/-- The IEEE binary64 fields, as extracted from a 64-bit bit pattern. The
    field types rule out invalid exponent and significand widths. -/
structure Fields where
  negative : Bool
  exponent : Fin 2048
  fraction : Fin 4503599627370496

/-- Extract the IEEE fields from an unsigned 64-bit word. This is the
    mathematical counterpart of Rust's `f64::to_bits` representation. -/
def fromBits (v : Fin 18446744073709551616) : Fields :=
  ⟨decide (9223372036854775808 ≤ v.val),
    ⟨v.val / 4503599627370496 % 2048,Nat.mod_lt _ (by decide)⟩,
    ⟨v.val % 4503599627370496,Nat.mod_lt _ (by decide)⟩⟩

def toBits (b : Fields) : Nat :=
  (if b.negative then 9223372036854775808 else 0)+
    b.exponent.val*4503599627370496+b.fraction.val

theorem bits_roundtrip (v : Fin 18446744073709551616) : toBits (fromBits v) = v.val := by
  have hv := v.isLt
  unfold toBits fromBits
  dsimp only
  by_cases h : 9223372036854775808 ≤ v.val <;> simp [h] <;> omega

/-- Exact rational interpretation. NaNs and infinities are rejected; signed
    zeros intentionally share the same exact-real interpretation. -/
def magnitude (b : Fields) : ℚ :=
  if b.exponent.val = 0 then (b.fraction.val : ℚ) / 2^1074
  else ((4503599627370496 + b.fraction.val : Nat) : ℚ) * 2^b.exponent.val / 2^1075

def decode (b : Fields) : Option ℚ :=
  if b.exponent.val = 2047 then none
  else some (if b.negative then -magnitude b else magnitude b)

theorem finite_iff (b : Fields) : (decode b).isSome = true ↔ b.exponent.val ≠ 2047 := by
  by_cases h : b.exponent.val = 2047 <;> simp [decode,h]

theorem nonfinite (b : Fields) (h : b.exponent.val = 2047) : decode b = none := by
  simp [decode,h]

theorem signed_zero (b : Fields) (he : b.exponent.val = 0) (hf : b.fraction.val = 0) :
    decode b = some 0 := by simp [decode,magnitude,he,hf]

theorem positive_subnormal (b : Fields) (hs : b.negative = false) (he : b.exponent.val = 0) :
    decode b = some ((b.fraction.val : ℚ)/2^1074) := by simp [decode,magnitude,hs,he]

theorem positive_normal (b : Fields) (hs : b.negative = false)
    (he : b.exponent.val ≠ 0) (hf : b.exponent.val ≠ 2047) :
    decode b = some (((4503599627370496 + b.fraction.val : Nat) : ℚ)*2^b.exponent.val/2^1075) := by
  simp [decode,magnitude,hs,he,hf]

/-- A nonzero significand or normal exponent gives strictly positive magnitude,
including every subnormal. This eliminates the need for a machine comparison
oracle when checking a decoded logarithm or reciprocal domain. -/
theorem magnitude_pos_iff (b : Fields) :
    0 < magnitude b ↔ b.exponent.val ≠ 0 ∨ b.fraction.val ≠ 0 := by
  by_cases he : b.exponent.val = 0
  · simp [magnitude,he]
    omega
  · simp [magnitude,he]
    positivity

theorem magnitude_nonneg (b : Fields) : 0 ≤ magnitude b := by
  unfold magnitude
  split <;> positivity

theorem magnitude_ne_zero_iff (b : Fields) :
    magnitude b ≠ 0 ↔ b.exponent.val ≠ 0 ∨ b.fraction.val ≠ 0 := by
  rw [← magnitude_pos_iff]
  exact ⟨fun h => lt_of_le_of_ne (magnitude_nonneg b) (Ne.symm h), ne_of_gt⟩

/-- The complete exact-rational domain of a finite decoded logarithm. -/
theorem decode_pos_iff (b : Fields) :
    (∃ x : ℚ, decode b = some x ∧ 0 < x) ↔
    b.exponent.val ≠ 2047 ∧ b.negative = false ∧
      (b.exponent.val ≠ 0 ∨ b.fraction.val ≠ 0) := by
  by_cases he : b.exponent.val = 2047
  · simp [decode,he]
  cases hs : b.negative
  · simp [decode,he,hs,magnitude_pos_iff]
  · simp [decode,he,hs,not_lt.mpr (magnitude_nonneg b)]

/-- The complete exact-rational domain of a finite decoded reciprocal. -/
theorem decode_nonzero_iff (b : Fields) :
    (∃ x : ℚ, decode b = some x ∧ x ≠ 0) ↔
    b.exponent.val ≠ 2047 ∧ (b.exponent.val ≠ 0 ∨ b.fraction.val ≠ 0) := by
  by_cases he : b.exponent.val = 2047
  · simp [decode,he]
  cases hs : b.negative <;> simp [decode,he,hs,magnitude_ne_zero_iff]

/-- The word-level domain test used by native logarithm guards. -/
theorem word_positive_iff (w : Fin 18446744073709551616) :
    (∃ x : ℚ, decode (fromBits w) = some x ∧ 0 < x) ↔
    0 < w.val ∧ w.val < 9218868437227405312 := by
  rw [decode_pos_iff]
  have hw := w.isLt
  simp [fromBits]
  omega

/-- The word-level reciprocal guard strips only the sign bit. -/
theorem word_nonzero_iff (w : Fin 18446744073709551616) :
    (∃ x : ℚ, decode (fromBits w) = some x ∧ x ≠ 0) ↔
    0 < w.val % 9223372036854775808 ∧
      w.val % 9223372036854775808 < 9218868437227405312 := by
  rw [decode_nonzero_iff]
  have hw := w.isLt
  simp [fromBits]
  omega

/-- Check the actual finite result bits against an independently computed
    exact rational reference. Unlike assuming a rounding oracle, this can
    reject a wrong result, wrong rounding mode or excessive local error. -/
def accept (out : Fields) (exact tol : ℚ) : Bool :=
  match decode out with
  | some v => decide (|v-exact| ≤ tol)
  | none => false

theorem accept_sound (out : Fields) (exact tol : ℚ) (h : accept out exact tol = true) :
    ∃ v : ℚ, decode out = some v ∧ |v-exact| ≤ tol := by
  unfold accept at h
  cases hd : decode out with
  | none => simp [hd] at h
  | some v => exact ⟨v,rfl,by simpa [hd] using h⟩

theorem accept_real (out : Fields) (exact tol : ℚ) (h : accept out exact tol = true) :
    ∃ v : ℚ, decode out = some v ∧ |(v : ℝ)-(exact : ℝ)| ≤ (tol : ℝ) := by
  obtain ⟨v,hv,he⟩ := accept_sound out exact tol h
  exact ⟨v,hv,by exact_mod_cast he⟩

inductive Op where | add | sub | mul | div | fma

/-- Exact local reference for already-decoded machine operands. Division by
    zero is rejected. FMA is a single exact multiply-add before rounding. -/
def reference (op : Op) (a b c : ℚ) : Option ℚ :=
  match op with
  | .add => some (a+b) | .sub => some (a-b) | .mul => some (a*b)
  | .div => if b = 0 then none else some (a/b)
  | .fma => some (a*b+c)

def check (op : Op) (a b c out : Fields) (tol : ℚ) : Bool :=
  match decode a, decode b, decode c with
  | some x, some y, some z =>
    match reference op x y z with
    | some exact => accept out exact tol
    | none => false
  | _,_,_ => false

theorem check_sound (op : Op) (a b c out : Fields) (tol : ℚ) (h : check op a b c out tol = true) :
    ∃ x y z exact result : ℚ, decode a = some x ∧ decode b = some y ∧ decode c = some z ∧
      reference op x y z = some exact ∧ decode out = some result ∧ |result-exact| ≤ tol := by
  unfold check at h
  cases ha : decode a <;> cases hb : decode b <;> cases hc : decode c <;> simp only [ha,hb,hc] at h
  all_goals try contradiction
  rename_i x y z
  cases hr : reference op x y z with
  | none => simp [hr] at h
  | some exact =>
    obtain ⟨v,hv,he⟩ := accept_sound out exact tol (by simpa [hr] using h)
    exact ⟨x,y,z,exact,v,rfl,rfl,rfl,hr,hv,he⟩

/-- Local absolute+relative error budget, including half the smallest
    subnormal. This is a *checked* criterion, not a proof of hardware IEEE
    conformance. -/
def budget (x : ℚ) : ℚ := |x|/2^53 + 1/2^1075

theorem budget_nonneg (x : ℚ) : 0 ≤ budget x := by unfold budget; positivity

end AxiomADResearch.Binary64Certificate

open AxiomADResearch.Binary64Certificate in
#eval show IO Unit from do
  let one := fromBits ⟨4607182418800017408,by decide⟩
  let two := fromBits ⟨4611686018427387904,by decide⟩
  let zero := fromBits ⟨0,by decide⟩
  let negZero := fromBits ⟨9223372036854775808,by decide⟩
  let tiny := fromBits ⟨1,by decide⟩
  let inf := fromBits ⟨9218868437227405312,by decide⟩
  let nan := fromBits ⟨9221120237041090560,by decide⟩
  unless decode one == some 1 && decode two == some 2 && decode negZero == some 0 &&
      decode tiny == some (1/2^1074) && (decode inf).isNone && (decode nan).isNone &&
      check .add one one zero two 0 && !(check .add one one zero one 0) &&
      !(check .div one zero zero inf 1) do
    throw (IO.userError "binary64 certificate fixture")
  IO.println "PASS binary64 normal/subnormal/zero/exception and arithmetic rejection fixtures"
