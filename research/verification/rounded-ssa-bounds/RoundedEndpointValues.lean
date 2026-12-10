import RoundedWordOrder
import Binary64Certificate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Numerical meaning of the finite binary64 rank. This small module uses
    the exact rational decoder, avoiding the full native arithmetic imports.
    `units` has the same formula as NativeBinary64Rounding.indexMagnitude;
    their definitional equality will be used in the rounded-kernel bridge. -/
namespace AxiomADResearch.RoundedEndpointValues
open RoundedWordOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

def fractionUnit : Nat := 4503599627370496

def coeff (w : Nat) : Nat := if w / fractionUnit = 0 then w % fractionUnit else fractionUnit + w % fractionUnit

def power (w : Nat) : Nat := w / fractionUnit - 1

def units (w : Nat) : Nat := coeff w * 2^power w

/-- Every step of the ordered finite-word lattice has exactly its local ULP.
    This includes the subnormal/normal boundary and the virtual overflow step. -/
theorem units_succ (w : Nat) :
    units (w+1) = units w + 2^power w := by
  have hf : w % fractionUnit < fractionUnit := Nat.mod_lt _ (by decide)
  unfold units coeff power
  by_cases h : w % fractionUnit + 1 = fractionUnit
  · have he : (w+1)/fractionUnit = w/fractionUnit+1 := by unfold fractionUnit at *; omega
    have hfr : (w+1)%fractionUnit = 0 := by unfold fractionUnit at *; omega
    rw [he,hfr]
    by_cases hz : w / fractionUnit = 0
    · simp [hz]
      omega
    · have hp : w/fractionUnit+1-1 = (w/fractionUnit-1)+1 := by
        have hpos : 0 < w/fractionUnit := Nat.pos_of_ne_zero hz
        omega
      rw [hp,Nat.pow_succ]
      simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,hz,Nat.add_zero]
      have hsum : fractionUnit+w%fractionUnit+1 = 2*fractionUnit := by omega
      rw [← Nat.add_one_mul,hsum]
      ac_rfl
  · have he : (w+1)/fractionUnit = w/fractionUnit := by unfold fractionUnit at *; omega
    have hfr : (w+1)%fractionUnit = w%fractionUnit+1 := by unfold fractionUnit at *; omega
    rw [he,hfr]
    split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.add_assoc]

theorem units_strictMono : StrictMono units := by
  apply strictMono_nat_of_lt_succ
  intro w
  rw [units_succ]
  have h : 0 < 2^power w := Nat.pow_pos (by decide)
  omega

theorem units_zero : units 0 = 0 := by decide

/-- Signed value at a lattice rank, in units of 2^-1074. -/
def scaledRank (r : Int) : Int :=
  if r < 0 then -(units (-r).toNat : Int) else (units r.toNat : Int)

def valueAtRank (r : Int) : ℚ := (scaledRank r : ℚ)/2^1074

abbrev value (w : Word) : ℚ := valueAtRank (rank w)

theorem scaledRank_strictMono : StrictMono scaledRank := by
  intro a b hab
  unfold scaledRank
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp only [ha,hb,ite_true,ite_false]
  · have hh : (-b).toNat < (-a).toNat := by omega
    have hh' := units_strictMono hh
    omega
  · have hh : 0 < (-a).toNat := by omega
    have hm := units_strictMono hh
    rw [units_zero] at hm
    omega
  · omega
  · have hh : a.toNat < b.toNat := by omega
    have hm := units_strictMono hh
    omega

theorem valueAtRank_strictMono : StrictMono valueAtRank := by
  intro a b h
  unfold valueAtRank
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast scaledRank_strictMono h

theorem value_le_iff (a b : Word) : value a ≤ value b ↔ rank a ≤ rank b :=
  valueAtRank_strictMono.le_iff_le

theorem value_lt_iff (a b : Word) : value a < value b ↔ rank a < rank b :=
  valueAtRank_strictMono.lt_iff_lt

theorem valueAtRank_zero : valueAtRank 0 = 0 := by
  simp [valueAtRank,scaledRank,units_zero]

theorem valueAtRank_nat (k : Nat) : valueAtRank (k : Int) = (units k : ℚ)/2^1074 := by
  simp [valueAtRank,scaledRank]

theorem valueAtRank_neg_nat (k : Nat) : valueAtRank (-(k : Int)) = -((units k : ℚ)/2^1074) := by
  by_cases hk : k=0
  · subst k
    simp [valueAtRank_zero,units_zero]
  · have hp : 0<k := by omega
    simp [valueAtRank,scaledRank,hp,neg_div]

theorem rank_magnitude (w : Word) : rank w =
    if w.toNat < sign then (magnitudeIndex w : Int) else -(magnitudeIndex w : Int) := by
  have hw := w.isLt
  change w.toNat < 18446744073709551616 at hw
  unfold rank rankNat magnitudeIndex sign
  by_cases h : w.toNat < 9223372036854775808 <;> simp only [h,ite_true,ite_false] <;> omega

theorem decoder_magnitude (w : Word) :
    Binary64Certificate.magnitude (Binary64Certificate.fromBits ⟨w.toNat,w.isLt⟩) =
      (units (magnitudeIndex w) : ℚ)/2^1074 := by
  let e := w.toNat / fractionUnit % 2048
  let f := w.toNat % fractionUnit
  have he : e = magnitudeIndex w / fractionUnit := by
    dsimp [e,magnitudeIndex,fractionUnit,sign]; omega
  have hf : f = magnitudeIndex w % fractionUnit := by
    dsimp [f,magnitudeIndex,fractionUnit,sign]; omega
  change (if e=0 then (f:ℚ)/2^1074 else ((fractionUnit+f:Nat):ℚ)*2^e/2^1075) = _
  unfold units coeff power
  rw [←he,←hf]
  by_cases hz : e=0
  · simp [hz]
  · simp only [hz,ite_false,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hp : (2:ℚ)^e = 2^(e-1)*2 := by
      conv_lhs => rw [show e=(e-1)+1 by omega,pow_succ]
    rw [hp,show (1075:Nat)=1074+1 by decide,pow_succ]
    ring

theorem decode_value (w : Word) (hw : finite w) :
    Binary64Certificate.decode (Binary64Certificate.fromBits ⟨w.toNat,w.isLt⟩) = some (value w) := by
  have he : w.toNat / 4503599627370496 % 2048 ≠ 2047 := by
    unfold finite finiteNat sign infinity at hw; omega
  unfold Binary64Certificate.decode
  change (if w.toNat/4503599627370496%2048=2047 then none else
    some (if decide (sign≤w.toNat) then -Binary64Certificate.magnitude (Binary64Certificate.fromBits ⟨w.toNat,w.isLt⟩)
      else Binary64Certificate.magnitude (Binary64Certificate.fromBits ⟨w.toNat,w.isLt⟩))) = _
  rw [ite_eq_right he,decoder_magnitude]
  change _ = some (valueAtRank (rank w))
  rw [rank_magnitude]
  by_cases h : w.toNat<sign
  · have hn : ¬sign≤w.toNat := by omega
    simp [h,hn,valueAtRank_nat]
  · have hp : sign≤w.toNat := by omega
    simp [h,hp,valueAtRank_neg_nat]

/-- Nonfinite values are never silently interpreted as finite rational data. -/
theorem decode_finite_iff (w : Word) :
    (Binary64Certificate.decode (Binary64Certificate.fromBits ⟨w.toNat,w.isLt⟩)).isSome = true ↔ finite w := by
  rw [Binary64Certificate.finite_iff]
  change w.toNat / 4503599627370496 % 2048 ≠ 2047 ↔ finiteNat w.toNat
  unfold finiteNat sign infinity
  omega

theorem finite_rank_bound (w : Word) (h : finite w) :
    -(infinity : Int) < rank w ∧ rank w < (infinity : Int) := by
  have hw := w.isLt
  change w.toNat < 18446744073709551616 at hw
  unfold finite finiteNat sign infinity at h
  unfold rank rankNat sign infinity
  by_cases hs : w.toNat < 9223372036854775808 <;> simp only [hs,ite_true,ite_false] <;> omega

end AxiomADResearch.RoundedEndpointValues
