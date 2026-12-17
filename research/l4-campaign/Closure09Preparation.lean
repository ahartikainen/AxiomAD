import Closure09Winner
import Closure09Seeds
import Closure09KeyLists

namespace AxiomAD.L4Campaign.Closure09
open Aeneas Aeneas.Std extrema_preparation.structured_matrix_grid
open AxiomAD.L4Campaign.MatrixGrid
open AxiomAD.L4Campaign.NativeExtremaPreparation
open AxiomAD.L4Campaign.StructuredWorkspace (seedAt seedAdmitted seedPost)
set_option autoImplicit false

theorem admission_active_length (xs : List KeyInput) (n : Nat) (m : Bool)
    (h : prepareAdmitted xs n m) : xs.length = n := h.1

theorem admission_positive (xs : List KeyInput) (n : Nat) (m : Bool)
    (h : prepareAdmitted xs n m) : 0 < n := by
  rw [←h.1]
  exact h.2.1.1

theorem admission_capacity (xs : List KeyInput) (n : Nat) (m : Bool)
    (h : prepareAdmitted xs n m) : n ≤ 1048576 := by
  rw [←h.1]
  exact h.2.1.2.1

theorem admission_mode_keys (xs : List KeyInput) (n : Nat) (m : Bool)
    (h : prepareAdmitted xs n m) : keysAdmitted xs (!m) := by
  cases m
  · exact (keys_admitted_mode xs).mp h.2.1
  · exact (keys_admitted_mode xs).mpr h.2.1

theorem admission_reject_length (xs : List KeyInput) (n : Nat) (m : Bool)
    (h : xs.length ≠ n) : ¬ prepareAdmitted xs n m := by
  intro ha
  exact h ha.1

theorem admission_reject_invalid (xs : List KeyInput) (n : Nat) (m : Bool)
    (h : ¬ keysAdmitted xs m) : ¬ prepareAdmitted xs n m := by
  intro ha
  exact h ha.2.1

theorem admission_reject_no_winner (xs : List KeyInput) (n : Nat) (m : Bool)
    (h : ¬ ∃ b, strictWinner (referenceKeys xs m) b) : ¬ prepareAdmitted xs n m := by
  intro ha
  exact h ha.2.2

theorem admission_seed_feasible (xs : List KeyInput) (n : Nat) (m : Bool) (b : Nat)
    (h : prepareAdmitted xs n m) (hb : strictWinner (referenceKeys xs m) b) :
    seedAdmitted n b := by
  have hh := hb.1
  rw [reference_keys_length, h.1] at hh
  exact ⟨admission_positive xs n m h,admission_capacity xs n m h,by omega⟩

theorem admission_reject_empty (n : Nat) (m : Bool) : ¬ prepareAdmitted [] n m := by
  intro h
  exact keys_admitted_empty m h.2.1

theorem admission_reject_oversize (xs : List KeyInput) (n : Nat) (m : Bool)
    (h : 1048576 < n) : ¬ prepareAdmitted xs n m := by
  intro ha
  have hc := admission_capacity xs n m ha
  omega

theorem preparation_none_iff {T : Type} (xs : List KeyInput) (n : Nat) (m : Bool) (w z : T) :
    preparePost xs n m w z none ↔ ¬ prepareAdmitted xs n m := Iff.rfl

theorem preparation_selected_bound {T : Type} (xs : List KeyInput) (n : Nat) (m : Bool)
    (w z : T) (b : Usize) (s : alloc.vec.Vec T)
    (h : preparePost xs n m w z (some (b,s))) : b.val < xs.length := by
  have hb := h.2.2.1.1
  rwa [reference_keys_length] at hb

theorem preparation_length {T : Type} (xs : List KeyInput) (n : Nat) (m : Bool)
    (w z : T) (b : Usize) (s : alloc.vec.Vec T)
    (h : preparePost xs n m w z (some (b,s))) : s.length = n :=
  h.2.2.2.1.trans h.1

theorem preparation_selected_seed {T : Type} (xs : List KeyInput) (n : Nat) (m : Bool)
    (w z : T) (b : Usize) (s : alloc.vec.Vec T)
    (h : preparePost xs n m w z (some (b,s))) : s.val[b.val]? = some w := by
  have hb := preparation_selected_bound xs n m w z b s h
  simpa [seedAt] using h.2.2.2.2 b.val hb

theorem preparation_other_seed {T : Type} (xs : List KeyInput) (n : Nat) (m : Bool)
    (w z : T) (b : Usize) (s : alloc.vec.Vec T) (j : Nat)
    (h : preparePost xs n m w z (some (b,s))) (hj : j < n) (hn : j ≠ b.val) :
    s.val[j]? = some z := by
  have hbound : j < xs.length := by rw [h.1]; exact hj
  simpa [seedAt,hn] using h.2.2.2.2 j hbound

theorem preparation_seed_post {T : Type} (xs : List KeyInput) (n : Nat) (m : Bool)
    (w z : T) (b : Usize) (s : alloc.vec.Vec T)
    (h : preparePost xs n m w z (some (b,s))) :
    seedPost n b.val w z (some s) := by
  have ha : prepareAdmitted xs n m := ⟨h.1,h.2.1,b.val,h.2.2.1⟩
  refine ⟨admission_seed_feasible xs n m b.val ha h.2.2.1,
    preparation_length xs n m w z b s h,?_⟩
  intro j hj
  exact h.2.2.2.2 j (by rw [h.1]; exact hj)

theorem preparation_seed_weight_unique {T : Type} (xs : List KeyInput) (n : Nat) (m : Bool)
    (w z : T) (b : Usize) (s : alloc.vec.Vec T) (j : Nat)
    (h : preparePost xs n m w z (some (b,s))) (hj : j < n) (hn : w ≠ z)
    (hw : s.val[j]? = some w) : j = b.val := by
  exact seed_post_weight_unique n b.val j w z s (preparation_seed_post xs n m w z b s h) hj hn hw

theorem preparation_success_excludes_none {T : Type} (xs : List KeyInput) (n : Nat) (m : Bool)
    (w z : T) (b : Usize) (s : alloc.vec.Vec T)
    (h : preparePost xs n m w z (some (b,s))) : ¬ preparePost xs n m w z none := by
  intro hn
  exact hn ⟨h.1,h.2.1,b.val,h.2.2.1⟩

theorem preparation_payload_independent {T S : Type} (xs : List KeyInput) (n : Nat) (m : Bool)
    (w z : T) (w' z' : S) (b c : Usize) (s : alloc.vec.Vec T) (t : alloc.vec.Vec S)
    (h : preparePost xs n m w z (some (b,s)))
    (h' : preparePost xs n m w' z' (some (c,t))) : b.val = c.val := by
  obtain ⟨v,hv⟩ := winner_value (referenceKeys xs m) b.val h.2.2.1
  obtain ⟨u,hu⟩ := winner_value (referenceKeys xs m) c.val h'.2.2.1
  exact (winner_pair_determined (referenceKeys xs m) b.val c.val v u
    h.2.2.1 h'.2.2.1 hv hu).1

theorem preparation_seed_lookup_agreement {T : Type} (xs : List KeyInput) (n : Nat) (m : Bool)
    (w z : T) (b c : Usize) (s t : alloc.vec.Vec T) (j : Nat)
    (h : preparePost xs n m w z (some (b,s)))
    (h' : preparePost xs n m w z (some (c,t))) (hj : j < n) :
    s.val[j]? = t.val[j]? := by
  have hi := preparation_payload_independent xs n m w z w z b c s t h h'
  have hb : j < xs.length := by rw [h.1]; exact hj
  rw [h.2.2.2.2 j hb,h'.2.2.2.2 j hb,hi]

end AxiomAD.L4Campaign.Closure09
