import NativeBinary64Dispatch
import Binary64Certificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace AxiomADResearch.NativeBinary64Rounding
open Aeneas Aeneas.Std Result native_guards NativeBinary64Cells NativeBinary64Arithmetic NativeBinary64Dispatch

/-- The nonnegative ordered bit-pattern lattice, in units of 2^-1074.
    Index `2047 * fractionUnit` is the virtual overflow successor 2^1024.
    The definition is also total beyond that index; those indices are not
    binary64 finite values. -/
def indexCoeff (w : Nat) : Nat := if w / fractionUnit = 0 then w % fractionUnit else fractionUnit + w % fractionUnit

def indexPower (w : Nat) : Nat := w / fractionUnit - 1

def indexMagnitude (w : Nat) : Nat := indexCoeff w * 2^indexPower w

def infinityIndex : Nat := 9218868437227405312

def magnitudeIndex (w : Nat) : Nat := w % 9223372036854775808

/-- Every step of the ordered finite-word lattice has exactly its local ULP.
    This includes the subnormal/normal boundary and the virtual overflow step. -/
theorem index_succ (w : Nat) :
    indexMagnitude (w+1) = indexMagnitude w + 2^indexPower w := by
  have hf : w % fractionUnit < fractionUnit := Nat.mod_lt _ (by decide)
  unfold indexMagnitude indexCoeff indexPower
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

theorem index_strictMono : StrictMono indexMagnitude := by
  apply strictMono_nat_of_lt_succ
  intro w
  rw [index_succ]
  have h : 0 < 2^indexPower w := Nat.pow_pos (by decide)
  omega

theorem index_zero : indexMagnitude 0 = 0 := by decide

theorem upper_midpoint (w : Nat) :
    upperCell (indexCoeff w) * 2^indexPower w = 2*(indexMagnitude w+indexMagnitude (w+1)) := by
  rw [index_succ]
  unfold upperCell indexMagnitude
  ring

/-- At powers of two above the first normal binade, the predecessor is
    separated by half the current ULP. At all other positive indices the
    predecessor is separated by the same ULP. -/
theorem predecessor_power (w : Nat) (hw : 0 < w) :
    indexPower (w-1) = if indexPower w ≠ 0 ∧ indexCoeff w = fractionUnit then indexPower w-1 else indexPower w := by
  have hf : w % fractionUnit < fractionUnit := Nat.mod_lt _ (by decide)
  unfold indexPower indexCoeff
  by_cases h : w % fractionUnit = 0
  · have he : 0 < w/fractionUnit := by unfold fractionUnit at *; omega
    have hp : (w-1)/fractionUnit = w/fractionUnit-1 := by unfold fractionUnit at *; omega
    rw [hp,h]
    have he' : w/fractionUnit ≠ 0 := by omega
    simp only [he',ite_false,Nat.add_zero,and_true]
    split <;> omega
  · have he : (w-1)/fractionUnit = w/fractionUnit := by unfold fractionUnit at *; omega
    rw [he]
    split
    next hz => simp [hz]
    next hz => simp [h]

private theorem indexCoeff_pos (w : Nat) (hw : 0 < w) : 0 < indexCoeff w := by
  unfold indexCoeff
  split
  next h => unfold fractionUnit at *; omega
  next h => unfold fractionUnit; omega

theorem lower_midpoint (w : Nat) (hw : 0 < w) :
    lowerCell (indexCoeff w) (indexPower w) * 2^indexPower w = 2*(indexMagnitude (w-1)+indexMagnitude w) := by
  have hp := predecessor_power w hw
  have hs := index_succ (w-1)
  rw [show w-1+1 = w by omega] at hs
  have hm : 0 < indexCoeff w := indexCoeff_pos w hw
  have hz : indexCoeff w ≠ 0 := by omega
  unfold lowerCell
  rw [ite_eq_right hz]
  by_cases h : indexPower w ≠ 0 ∧ indexCoeff w = fractionUnit
  · rw [ite_eq_left h]
    rw [ite_eq_left h] at hp
    have hpow : 2^indexPower w = 2*2^indexPower (w-1) := by
      rw [hp]
      conv_lhs => rw [show indexPower w = indexPower w-1+1 by omega,Nat.pow_succ]
      ac_rfl
    rw [Nat.sub_mul]
    have hmag : indexMagnitude w = indexCoeff w*2^indexPower w := rfl
    rw [Nat.mul_assoc,hmag]
    omega
  · rw [ite_eq_right h]
    rw [ite_eq_right h] at hp
    rw [Nat.sub_mul,Nat.mul_assoc]
    have hmag : indexCoeff w*2^indexPower w = indexMagnitude w := rfl
    rw [hmag]
    rw [hp] at hs
    omega

/-- The low bit of a positive word is the parity of its significand. -/
theorem index_parity (w : Nat) : indexCoeff w % 2 = w % 2 := by
  unfold indexCoeff fractionUnit
  split <;> omega

theorem parts_index (w : Nat) (v : BinaryParts) (h : partsPost w (some v)) :
    v.coefficient.val = indexCoeff (magnitudeIndex w) ∧ v.power.val = indexPower (magnitudeIndex w) := by
  obtain ⟨_,_,hc,hp⟩ := h
  have he : w / fractionUnit % 2048 = magnitudeIndex w / fractionUnit := by
    unfold fractionUnit magnitudeIndex; omega
  have hf : w % fractionUnit = magnitudeIndex w % fractionUnit := by
    unfold fractionUnit magnitudeIndex; omega
  simp [indexCoeff,indexPower,← he,← hf,hc,hp]

theorem parts_index_finite (w : Nat) (v : BinaryParts) (h : partsPost w (some v)) :
    magnitudeIndex w < infinityIndex := by
  have he : w / fractionUnit % 2048 = magnitudeIndex w / fractionUnit := by
    unfold fractionUnit magnitudeIndex; omega
  have hn := h.1
  rw [he] at hn
  unfold fractionUnit magnitudeIndex infinityIndex at *
  omega

set_option exponentiation.threshold 2048 in
/-- Exact correspondence to the already-audited rational binary64 decoder. -/
theorem parts_decode (w : U64) (v : BinaryParts) (h : partsPost w.val (some v)) :
    Binary64Certificate.decode (Binary64Certificate.fromBits ⟨w.val,w.hBounds⟩) =
      some ((signedScaled v : ℚ) / 2^1074) := by
  obtain ⟨hf,hs,hc,hp⟩ := h
  let e := w.val / fractionUnit % 2048
  let f := w.val % fractionUnit
  have hm : Binary64Certificate.magnitude (Binary64Certificate.fromBits ⟨w.val,w.hBounds⟩) =
      ((v.coefficient.val : ℚ) * 2^v.power.val) / 2^1074 := by
    change (if e = 0 then (f : ℚ)/2^1074 else ((fractionUnit+f : Nat):ℚ)*2^e/2^1075) = _
    rw [hc,hp]
    change (if e = 0 then (f : ℚ)/2^1074 else ((fractionUnit+f : Nat):ℚ)*2^e/2^1075) =
      ((if e = 0 then f else fractionUnit+f : Nat):ℚ)*2^(e-1)/2^1074
    by_cases hz : e = 0
    · simp only [hz,ite_true,Nat.zero_sub,pow_zero,mul_one]
    · simp only [hz,ite_false]
      have hpow : (2:ℚ)^e = 2^(e-1)*2 := by
        conv_lhs => rw [show e = (e-1)+1 by omega,pow_succ]
      rw [hpow,show (1075:Nat) = 1074+1 by decide,pow_succ]
      ring
  unfold Binary64Certificate.decode
  change (if e = 2047 then none else some (if decide (9223372036854775808 ≤ w.val) then
    -Binary64Certificate.magnitude (Binary64Certificate.fromBits ⟨w.val,w.hBounds⟩) else
    Binary64Certificate.magnitude (Binary64Certificate.fromBits ⟨w.val,w.hBounds⟩))) = _
  rw [ite_eq_right hf,hm,← hs]
  unfold signedScaled signedCoeff
  cases v.negative <;> simp only [Bool.false_eq_true,ite_false,ite_true,Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,neg_div]

def realBetween (x lo hi : ℝ) (even : Bool) : Prop :=
  (lo < x ∨ (even = true ∧ lo = x)) ∧ (x < hi ∨ (even = true ∧ x = hi))

theorem between_cast (n lo hi : Nat) (even : Bool) (h : between n lo hi even) :
    realBetween (n : ℝ) (lo : ℝ) (hi : ℝ) even := by
  obtain ⟨hlo,hhi⟩ := h
  constructor
  · rcases hlo with h | ⟨he,h⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr ⟨he,by exact_mod_cast h⟩
  · rcases hhi with h | ⟨he,h⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr ⟨he,by exact_mod_cast h⟩

theorem between_divide (x lo hi k : ℝ) (even : Bool) (hk : 0 < k)
    (h : realBetween x (lo*k) (hi*k) even) : realBetween (x/k) lo hi even := by
  obtain ⟨hl,hu⟩ := h
  constructor
  · rcases hl with h | ⟨he,h⟩
    · exact Or.inl ((lt_div_iff₀ hk).2 h)
    · exact Or.inr ⟨he, (eq_div_iff (ne_of_gt hk)).2 h⟩
  · rcases hu with h | ⟨he,h⟩
    · exact Or.inl ((div_lt_iff₀ hk).2 h)
    · exact Or.inr ⟨he, (div_eq_iff (ne_of_gt hk)).2 h⟩

/-- x is the nonnegative exact result in units of the smallest subnormal. -/
def midpointCell (out : BinaryParts) (x : ℝ) : Prop :=
  realBetween (4*x)
    ((lowerCell out.coefficient.val out.power.val * 2^out.power.val : Nat) : ℝ)
    ((upperCell out.coefficient.val * 2^out.power.val : Nat) : ℝ)
    (decide (out.coefficient.val % 2 = 0))

/-- The round-to-nearest/ties-to-even criterion, including the virtual
    overflow neighbor. The other candidates are all nonnegative finite
    binary64 magnitudes plus that neighbor. The sign is checked separately. -/
def nearestEven (x : ℝ) (w : Nat) : Prop :=
  0 ≤ x ∧ w < infinityIndex ∧ ∀ j ≤ infinityIndex,
    |x - (indexMagnitude w : ℝ)| ≤ |x - (indexMagnitude j : ℝ)| ∧
    (j ≠ w → w % 2 ≠ 0 → |x - (indexMagnitude w : ℝ)| < |x - (indexMagnitude j : ℝ)|)

/-- A point in the candidate's tie-aware adjacent midpoint cell is globally
    nearest, with ties admitted only for an even significand. -/
theorem cell_nearest (w : U64) (v : BinaryParts) (x : ℝ)
    (hp : partsPost w.val (some v)) (hc : midpointCell v x) : nearestEven x (magnitudeIndex w.val) := by
  let k := magnitudeIndex w.val
  obtain ⟨hm,he⟩ := parts_index w.val v hp
  have hf := parts_index_finite w.val v hp
  unfold midpointCell at hc
  rw [hm,he,index_parity,upper_midpoint] at hc
  obtain ⟨hl,hu⟩ := hc
  have hl0 : 0 ≤ 4*x := by
    rcases hl with hh | ⟨_,hh⟩
    · exact le_trans (Nat.cast_nonneg _) hh.le
    · rw [← hh]; positivity
  refine ⟨by linarith,hf,?_⟩
  intro j hj
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have hk : 0 < k := by omega
    rw [lower_midpoint _ hk] at hl
    have hjk : (indexMagnitude j : ℝ) < indexMagnitude k := by exact_mod_cast index_strictMono hlt
    have hprev : (indexMagnitude j : ℝ) ≤ indexMagnitude (k-1) := by
      exact_mod_cast index_strictMono.monotone (show j ≤ k-1 by omega)
    have hb : (indexMagnitude j : ℝ) + indexMagnitude k ≤ 2*x := by
      rcases hl with h | ⟨_,h⟩ <;> push_cast at h <;> linarith
    have hx : 0 ≤ x-(indexMagnitude j : ℝ) := by linarith
    rw [abs_of_nonneg hx]
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    intro _ hodd
    have hs : (indexMagnitude j : ℝ) + indexMagnitude k < 2*x := by
      rcases hl with h | ⟨hev,_⟩
      · push_cast at h; linarith
      · exact False.elim (hodd (of_decide_eq_true hev))
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · subst j
    exact ⟨le_rfl,fun hn => False.elim (hn rfl)⟩
  · have hjk : (indexMagnitude k : ℝ) < indexMagnitude j := by exact_mod_cast index_strictMono hgt
    have hnext : (indexMagnitude (k+1) : ℝ) ≤ indexMagnitude j := by
      exact_mod_cast index_strictMono.monotone (show k+1 ≤ j by omega)
    have hb : 2*x ≤ (indexMagnitude k : ℝ)+indexMagnitude j := by
      rcases hu with h | ⟨_,h⟩ <;> push_cast at h <;> linarith
    have hx : x-(indexMagnitude j : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hx]
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    intro _ hodd
    have hs : 2*x < (indexMagnitude k : ℝ)+indexMagnitude j := by
      rcases hu with h | ⟨hev,_⟩
      · push_cast at h; linarith
      · exact False.elim (hodd (of_decide_eq_true hev))
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Convert the exact scaled-integer rational comparison to real cell
    membership. The common scale is arbitrary and positive. -/
theorem ratio_real_cell (n p d shift : Nat) (out : BinaryParts)
    (h : ratioSpec n p d out.coefficient.val (out.power.val+shift) out.power.val) :
    midpointCell out ((n:ℝ)*2^p/((d:ℝ)*2^shift*4)) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.1
  have hk : 0 < (d:ℝ)*2^shift := by positivity
  have h' := between_cast _ _ _ _ h.2.2.2
  push_cast at h'
  rw [pow_add] at h'
  have he (m : ℝ) : m*(d:ℝ)*(2^out.power.val*2^shift) = (m*2^out.power.val)*((d:ℝ)*2^shift) := by ring
  rw [he,he] at h'
  have hc := between_divide _ _ _ _ _ hk h'
  unfold midpointCell
  push_cast
  have hq : 4*((n:ℝ)*2^p/((d:ℝ)*2^shift*4)) = (n:ℝ)*2^p/((d:ℝ)*2^shift) := by ring
  rw [hq]
  exact hc

/-- The same bridge for a signed exact integer result; sign is an independent
    field of signedCell, so this theorem concerns magnitude only. -/
theorem signed_real_cell (exact : Int) (zeroSign : Bool) (out : BinaryParts) (i o : Nat)
    (h : signedCell exact zeroSign out i o) :
    midpointCell out ((exact.natAbs:ℝ)*2^i/(2^o*4)) := by
  have hk : 0 < (2:ℝ)^o := by positivity
  have h' := between_cast _ _ _ _ h.2.2
  push_cast at h'
  simp only [pow_add,← mul_assoc] at h'
  have hc := between_divide _ _ _ _ _ hk h'
  unfold midpointCell
  push_cast
  have hq : 4*((exact.natAbs:ℝ)*2^i/(2^o*4)) = (exact.natAbs:ℝ)*2^i/2^o := by ring
  rw [hq]
  exact hc

/-- Convert squared midpoints to ordinary square-root cell membership. -/
theorem root_real_cell (n p : Nat) (out : BinaryParts)
    (h : rootSpec n p out.coefficient.val out.power.val) :
    midpointCell out (Real.sqrt ((n:ℝ)*2^p)/4) := by
  let x : ℝ := (n:ℝ)*2^p
  let l : ℝ := ((lowerCell out.coefficient.val out.power.val * 2^out.power.val : Nat):ℝ)
  let u : ℝ := ((upperCell out.coefficient.val * 2^out.power.val : Nat):ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hsq := Real.sq_sqrt hx
  have hs := Real.sqrt_nonneg x
  have h' := between_cast _ _ _ _ h.2.2
  have hll : ((lowerCell out.coefficient.val out.power.val * lowerCell out.coefficient.val out.power.val * 2^(2*out.power.val) : Nat):ℝ) = l^2 := by
    dsimp [l]; push_cast; rw [Nat.mul_comm 2 out.power.val,pow_mul]; ring
  have huu : ((upperCell out.coefficient.val * upperCell out.coefficient.val * 2^(2*out.power.val) : Nat):ℝ) = u^2 := by
    dsimp [u]; push_cast; rw [Nat.mul_comm 2 out.power.val,pow_mul]; ring
  rw [hll,huu] at h'
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h'
  change realBetween x (l^2) (u^2) _ at h'
  change realBetween (4*(Real.sqrt x/4)) l u _
  rw [show 4*(Real.sqrt x/4) = Real.sqrt x by ring]
  obtain ⟨hlo,hhi⟩ := h'
  constructor
  · rcases hlo with h | ⟨he,h⟩
    · exact Or.inl (by nlinarith)
    · exact Or.inr ⟨he,by nlinarith⟩
  · rcases hhi with h | ⟨he,h⟩
    · exact Or.inl (by nlinarith)
    · exact Or.inr ⟨he,by nlinarith⟩

end AxiomADResearch.NativeBinary64Rounding
