import NativeExtremaPreparationProof
import Closure09Keys

namespace AxiomAD.L4Campaign.Closure09
open Aeneas Aeneas.Std extrema_preparation.structured_matrix_grid
open AxiomAD.L4Campaign.FiniteKeyReference
open AxiomAD.L4Campaign.MatrixGrid
open AxiomAD.L4Campaign.NativeExtremaPreparation
set_option autoImplicit false

theorem pair_direction_reject (x : KeyInput) (m : Bool)
    (h : x.direction.val / 4503599627370496 % 2048 = 2047) :
    pairKeyRef x m = none := by simp [pairKeyRef,h]

theorem pair_direction_finite (x : KeyInput) (m : Bool)
    (h : x.direction.val / 4503599627370496 % 2048 ≠ 2047) :
    pairKeyRef x m = finiteKeyRef x.value.val m := by simp [pairKeyRef,h]

theorem pair_value_reject (x : KeyInput) (m : Bool)
    (h : x.value.val / 4503599627370496 % 2048 = 2047) :
    pairKeyRef x m = none := by
  unfold pairKeyRef
  split
  · rfl
  · exact key_nonfinite_reject x.value.val m h

theorem pair_mode_validity (x : KeyInput) :
    (pairKeyRef x false).isSome = (pairKeyRef x true).isSome := by
  unfold pairKeyRef
  split
  · rfl
  · exact key_mode_validity x.value.val

theorem key_at_input (xs : List KeyInput) (m : Bool) (i : Nat) (x : KeyInput)
    (h : xs[i]? = some x) : keyAt xs m i = pairKeyRef x m := by simp [keyAt,h]

theorem key_at_missing (xs : List KeyInput) (m : Bool) (i : Nat)
    (h : xs[i]? = none) : keyAt xs m i = none := by simp [keyAt,h]

theorem key_at_mode_validity (xs : List KeyInput) (i : Nat) :
    (keyAt xs false i).isSome = (keyAt xs true i).isSome := by
  unfold keyAt
  cases h : xs[i]? with
  | none => rfl
  | some x => exact pair_mode_validity x

theorem key_prefix_length (xs : List KeyInput) (m : Bool) (n : Nat) :
    (keyPrefix xs m n).length = n := by simp [keyPrefix]

theorem reference_keys_length (xs : List KeyInput) (m : Bool) :
    (referenceKeys xs m).length = xs.length := by simp [referenceKeys,keyPrefix]

theorem key_prefix_empty (xs : List KeyInput) (m : Bool) : keyPrefix xs m 0 = [] := by
  simp [keyPrefix]

theorem key_prefix_extend (xs : List KeyInput) (m : Bool) (n : Nat) :
    keyPrefix xs m (n+1) = keyPrefix xs m n ++ [(keyAt xs m n).getD 0] := by
  simp [keyPrefix,List.range_succ]

theorem key_valid_empty (xs : List KeyInput) (m : Bool) : keyValid xs m 0 := by
  simp [keyValid]

theorem key_valid_prefix (xs : List KeyInput) (m : Bool) (n k : Nat)
    (h : keyValid xs m n) (hk : k ≤ n) : keyValid xs m k := by
  intro i hi
  exact h i (by omega)

theorem key_valid_extend (xs : List KeyInput) (m : Bool) (n : Nat)
    (h : keyValid xs m n) (hn : (keyAt xs m n).isSome = true) :
    keyValid xs m (n+1) := by
  intro i hi
  by_cases he : i = n
  · simpa [he] using hn
  · exact h i (by omega)

theorem key_valid_reject_missing (xs : List KeyInput) (m : Bool) (n i : Nat)
    (hi : i < n) (h : keyAt xs m i = none) : ¬ keyValid xs m n := by
  intro hv
  have hh := hv i hi
  simp [h] at hh

theorem key_valid_mode (xs : List KeyInput) (n : Nat) :
    keyValid xs false n ↔ keyValid xs true n := by
  constructor
  · intro h i hi
    rw [←key_at_mode_validity xs i]
    exact h i hi
  · intro h i hi
    rw [key_at_mode_validity xs i]
    exact h i hi

theorem keys_admitted_mode (xs : List KeyInput) :
    keysAdmitted xs false ↔ keysAdmitted xs true := by
  unfold keysAdmitted
  rw [key_valid_mode xs xs.length]

theorem keys_admitted_empty (m : Bool) : ¬ keysAdmitted [] m := by simp [keysAdmitted]

theorem keys_admitted_over_capacity (xs : List KeyInput) (m : Bool)
    (h : 1048576 < xs.length) : ¬ keysAdmitted xs m := by
  intro ha
  have hc := ha.2.1
  omega

theorem keys_admitted_missing (xs : List KeyInput) (m : Bool) (i : Nat)
    (hi : i < xs.length) (h : keyAt xs m i = none) : ¬ keysAdmitted xs m := by
  intro ha
  exact key_valid_reject_missing xs m xs.length i hi h ha.2.2

end AxiomAD.L4Campaign.Closure09
