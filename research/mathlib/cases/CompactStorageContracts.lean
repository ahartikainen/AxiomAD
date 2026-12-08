import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace AxiomADResearch.CompactStorageContracts

/-- Integer quotient rounded to nearest, ties to an even quotient. The
    caller supplies the positive quantum denominator. -/
def nearestEven (n d : Nat) : Nat :=
  n/d + if 2*(n%d) > d ∨ (2*(n%d) = d ∧ n/d % 2 = 1) then 1 else 0

/-- The selected quotient is within half a quantum of the input. This
    theorem concerns mathematical integers, not the native bit shifts. -/
theorem nearest_even_error (n d : Nat) (hd : 0 < d) :
    2 * (nearestEven n d * d) ≤ 2*n+d ∧ 2*n ≤ 2*(nearestEven n d*d)+d := by
  have h := Nat.div_add_mod n d
  have hr := Nat.mod_lt n hd
  unfold nearestEven
  split
  · rename_i hround
    rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (n/d) d] at *
    omega
  · rename_i hround
    rw [Nat.add_zero, Nat.mul_comm (n/d) d]
    omega

theorem nearest_even_tie (n d : Nat) (h : 2*(n%d) = d) :
    nearestEven n d % 2 = 0 := by
  unfold nearestEven
  split <;> omega

theorem nearest_even_below (n d : Nat) (h : 2*(n%d) < d) :
    nearestEven n d = n/d := by
  unfold nearestEven
  split <;> omega

theorem nearest_even_above (n d : Nat) (h : d < 2*(n%d)) :
    nearestEven n d = n/d+1 := by
  unfold nearestEven
  split <;> omega

inductive Choice where | half | bfloat | single | double
  deriving DecidableEq

/-- Candidates are the original binary64 words after narrowing and widening;
    none represents a rejected conversion. Equality includes signed zero. -/
def choose (original : List UInt64) (h b s : Option (List UInt64)) : Choice :=
  if h = some original then .half
  else if b = some original then .bfloat
  else if s = some original then .single
  else .double

def selected (original : List UInt64) (h b s : Option (List UInt64)) : Choice → Option (List UInt64)
  | .half => h | .bfloat => b | .single => s | .double => some original

/-- The chosen storage preserves every original word, rather than only
    its mathematical real value. The correctness of native widening is a
    separate implementation correspondence obligation. -/
theorem choose_sound (original : List UInt64) (h b s : Option (List UInt64)) :
    selected original h b s (choose original h b s) = some original := by
  unfold choose
  split
  · simpa [selected] using ‹h = some original›
  · split
    · simpa [selected] using ‹b = some original›
    · split
      · simpa [selected] using ‹s = some original›
      · rfl

theorem choose_half (original : List UInt64) (h b s : Option (List UInt64)) :
    choose original h b s = .half ↔ h = some original := by
  by_cases hh : h = some original <;> by_cases hb : b = some original <;>
    by_cases hs : s = some original <;> simp [choose,hh,hb,hs]

theorem choose_double (original : List UInt64) (h b s : Option (List UInt64)) :
    choose original h b s = .double ↔
      h ≠ some original ∧ b ≠ some original ∧ s ≠ some original := by
  by_cases hh : h = some original <;> by_cases hb : b = some original <;>
    by_cases hs : s = some original <;> simp [choose,hh,hb,hs]

end AxiomADResearch.CompactStorageContracts
