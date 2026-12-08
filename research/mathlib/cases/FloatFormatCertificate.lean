import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace AxiomADResearch.FloatFormatCertificate

inductive Format where
  | binary16 | bfloat16 | binary32 | binary64
  deriving DecidableEq, Repr

def fractionBits : Format → Nat
  | .binary16 => 10 | .bfloat16 => 7 | .binary32 => 23 | .binary64 => 52

def exponentBits : Format → Nat
  | .binary16 => 5 | .bfloat16 => 8 | .binary32 => 8 | .binary64 => 11

def bias : Format → Nat
  | .binary16 => 15 | .bfloat16 => 127 | .binary32 => 127 | .binary64 => 1023

def fractionCount (f : Format) : Nat := 2 ^ fractionBits f
def exponentCount (f : Format) : Nat := 2 ^ exponentBits f
def signMask (f : Format) : Nat := fractionCount f * exponentCount f
def wordCount (f : Format) : Nat := 2 * signMask f

def precision (f : Format) : Nat := fractionBits f + 1

theorem fraction_pos (f : Format) : 0 < fractionCount f := by cases f <;> decide
theorem exponent_pos (f : Format) : 0 < exponentCount f := by cases f <;> decide

structure Fields (f : Format) where
  negative : Bool
  exponent : Fin (exponentCount f)
  fraction : Fin (fractionCount f)

def fromBits (f : Format) (w : Fin (wordCount f)) : Fields f :=
  ⟨decide (signMask f ≤ w.val),
    ⟨w.val / fractionCount f % exponentCount f,Nat.mod_lt _ (exponent_pos f)⟩,
    ⟨w.val % fractionCount f,Nat.mod_lt _ (fraction_pos f)⟩⟩

def toBits (b : Fields f) : Nat :=
  (if b.negative then signMask f else 0)+b.exponent.val*fractionCount f+b.fraction.val

/-- Encoding after decoding preserves every raw word, including NaN
    payloads and signed zeros; their numeric interpretation is separate. -/
theorem bits_roundtrip (f : Format) (w : Fin (wordCount f)) : toBits (fromBits f w) = w.val := by
  have hw := w.isLt
  unfold toBits fromBits
  dsimp only
  by_cases h : signMask f ≤ w.val
  · simp [h]
    cases f <;> simp [wordCount,signMask,fractionCount,exponentCount,fractionBits,exponentBits] at * <;> omega
  · simp [h]
    cases f <;> simp [wordCount,signMask,fractionCount,exponentCount,fractionBits,exponentBits] at * <;> omega

def magnitude (b : Fields f) : ℚ :=
  if b.exponent.val = 0 then (b.fraction.val : ℚ) / 2^(bias f + fractionBits f - 1)
  else ((fractionCount f+b.fraction.val : Nat) : ℚ)*2^b.exponent.val/2^(bias f+fractionBits f)

def decode (b : Fields f) : Option ℚ :=
  if b.exponent.val = exponentCount f - 1 then none
  else some (if b.negative then -magnitude b else magnitude b)

def decodeWord (f : Format) (w : Nat) : Option ℚ :=
  if h : w < wordCount f then decode (fromBits f ⟨w,h⟩) else none

theorem finite_iff (b : Fields f) : (decode b).isSome = true ↔ b.exponent.val ≠ exponentCount f - 1 := by
  by_cases h : b.exponent.val = exponentCount f - 1 <;> simp [decode,h]

theorem magnitude_nonneg (b : Fields f) : 0 ≤ magnitude b := by unfold magnitude; split <;> positivity

theorem signed_zero (b : Fields f) (he : b.exponent.val = 0) (hm : b.fraction.val = 0) : decode b = some 0 := by
  have hn : exponentCount f - 1 ≠ 0 := by cases f <;> decide
  simp [decode,magnitude,he,hm,Ne.symm hn]

theorem decodeWord_width (f : Format) (w : Nat) (q : ℚ) (h : decodeWord f w = some q) : w < wordCount f := by
  unfold decodeWord at h
  split at h
  next hw => exact hw
  next _ => contradiction

/-- Local normal/subnormal budget. This is the sharper max form, not the
    conservative sum of both errors. -/
def budget (f : Format) (x : ℚ) : ℚ :=
  max (|x| / 2^precision f) (1 / 2^(bias f + fractionBits f))

theorem budget_nonneg (f : Format) (x : ℚ) : 0 ≤ budget f x := by unfold budget; positivity

inductive Op where | add | sub | mul | div | fma
  deriving DecidableEq, Repr

def reference : Op → ℚ → ℚ → ℚ → Option ℚ
  | .add, a,b,_ => some (a+b)
  | .sub, a,b,_ => some (a-b)
  | .mul, a,b,_ => some (a*b)
  | .div, a,b,_ => if b = 0 then none else some (a/b)
  | .fma, a,b,c => some (a*b+c)

/-- Checks actual reported bit words against an exact rational target.
    A successful result has a numerical bound, not necessarily the unique
    ties-to-even word. Nonfinite operands/results are rejected. -/
def check (f : Format) (op : Op) (a b c out : Nat) : Bool :=
  match decodeWord f a, decodeWord f b, decodeWord f c, decodeWord f out with
  | some x,some y,some z,some r =>
    match reference op x y z with
    | some v => decide (|r-v| ≤ budget f v)
    | none => false
  | _,_,_,_ => false

theorem check_sound (f : Format) (op : Op) (a b c out : Nat) (h : check f op a b c out = true) :
    ∃ x y z r v : ℚ, decodeWord f a = some x ∧ decodeWord f b = some y ∧ decodeWord f c = some z ∧
      decodeWord f out = some r ∧ reference op x y z = some v ∧ |r-v| ≤ budget f v := by
  unfold check at h
  cases ha : decodeWord f a <;> cases hb : decodeWord f b <;> cases hc : decodeWord f c <;>
    cases ho : decodeWord f out <;> simp only [ha,hb,hc,ho] at h
  all_goals try contradiction
  rename_i x y z r
  cases hr : reference op x y z with
  | none => simp [hr] at h
  | some v => exact ⟨x,y,z,r,v,rfl,rfl,rfl,rfl,hr,by simpa [hr] using h⟩

theorem check_real (f : Format) (op : Op) (a b c out : Nat) (h : check f op a b c out = true) :
    ∃ x y z r v : ℚ, decodeWord f a = some x ∧ decodeWord f b = some y ∧ decodeWord f c = some z ∧
      decodeWord f out = some r ∧ reference op x y z = some v ∧ |(r:ℝ)-(v:ℝ)| ≤ (budget f v:ℝ) := by
  obtain ⟨x,y,z,r,v,ha,hb,hc,ho,hr,he⟩ := check_sound f op a b c out h
  exact ⟨x,y,z,r,v,ha,hb,hc,ho,hr,by exact_mod_cast he⟩

-- Cross-format conversions are checked at the destination precision.
def checkCast (src dst : Format) (a out : Nat) : Bool :=
  match decodeWord src a, decodeWord dst out with
  | some x,some y => decide (|y-x| ≤ budget dst x)
  | _,_ => false

theorem cast_sound (src dst : Format) (a out : Nat) (h : checkCast src dst a out = true) :
    ∃ x y : ℚ, decodeWord src a = some x ∧ decodeWord dst out = some y ∧ |y-x| ≤ budget dst x := by
  unfold checkCast at h
  cases ha : decodeWord src a <;> cases ho : decodeWord dst out <;> simp only [ha,ho] at h
  all_goals try contradiction
  rename_i x y
  exact ⟨x,y,rfl,rfl,by simpa using h⟩

-- Executable regression tests; not additional mathematical theorems.
#eval show IO Unit from do
  unless decodeWord .binary16 15360 == some 1 && decodeWord .bfloat16 16256 == some 1 &&
      decodeWord .binary32 1065353216 == some 1 && decodeWord .binary64 4607182418800017408 == some 1 &&
      check .binary32 .add 1065353216 1065353216 0 1073741824 &&
      !(check .binary32 .add 1065353216 1065353216 0 1065353216) &&
      !(check .binary16 .div 15360 0 0 31744) &&
      checkCast .binary64 .binary16 4607182418800017408 15360 &&
      !(checkCast .binary64 .binary16 4607182418800017408 65536) &&
      !(checkCast .binary64 .binary16 4607182418800017408 16384) do
    throw (IO.userError "four-format certificate fixtures")
  IO.println "PASS ten four-format certificate fixtures"

end AxiomADResearch.FloatFormatCertificate
