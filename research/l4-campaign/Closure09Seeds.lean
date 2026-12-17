import NativeExtremaPreparationProof

namespace AxiomAD.L4Campaign.Closure09
open Aeneas Aeneas.Std
open AxiomAD.L4Campaign.StructuredWorkspace (seedAt seedAdmitted seedPost)
set_option autoImplicit false

theorem seed_selected {T : Type} (b : Nat) (w z : T) : seedAt b w z b = w := by simp [seedAt]
theorem seed_other {T : Type} (b j : Nat) (w z : T) (h : j ≠ b) :
    seedAt b w z j = z := by simp [seedAt,h]
theorem seed_equal_payload {T : Type} (b j : Nat) (w : T) : seedAt b w w j = w := by simp [seedAt]

theorem seed_map_payload {T S : Type} (f : T → S) (b j : Nat) (w z : T) :
    f (seedAt b w z j) = seedAt b (f w) (f z) j := by
  by_cases h : j = b <;> simp [seedAt,h]

theorem seed_weight_iff {T : Type} (b j : Nat) (w z : T) (h : w ≠ z) :
    seedAt b w z j = w ↔ j = b := by
  by_cases e : j = b <;> simp [seedAt,e,Ne.symm h]

theorem seed_zero_iff {T : Type} (b j : Nat) (w z : T) (h : w ≠ z) :
    seedAt b w z j = z ↔ j ≠ b := by
  by_cases e : j = b <;> simp [seedAt,e,h]

theorem seed_shift {T : Type} (b j k : Nat) (w z : T) :
    seedAt (b+k) w z (j+k) = seedAt b w z j := by
  by_cases h : j = b
  · simp [seedAt,h]
  · have hn : j+k ≠ b+k := by omega
    simp [seedAt,h,hn]

theorem seed_distinguishes_indices {T : Type} (a b : Nat) (w z : T) (hne : a ≠ b)
    (hwz : w ≠ z) : seedAt a w z a ≠ seedAt b w z a := by
  simpa [seedAt,hne] using hwz

theorem seed_admitted_positive (n b : Nat) (h : seedAdmitted n b) : 0 < n := h.1
theorem seed_admitted_capacity (n b : Nat) (h : seedAdmitted n b) : n ≤ 1048576 := h.2.1
theorem seed_admitted_selected (n b : Nat) (h : seedAdmitted n b) : b < n := h.2.2
theorem seed_admitted_zero (b : Nat) : ¬ seedAdmitted 0 b := by simp [seedAdmitted]
theorem seed_admitted_out_of_range (n b : Nat) (h : n ≤ b) : ¬ seedAdmitted n b := by
  intro ha
  have hb := ha.2.2
  omega
theorem seed_admitted_over_capacity (n b : Nat) (h : 1048576 < n) : ¬ seedAdmitted n b := by
  intro ha
  have hb := ha.2.1
  omega
theorem seed_admitted_increase (n m b : Nat) (h : seedAdmitted n b)
    (hnm : n ≤ m) (hm : m ≤ 1048576) : seedAdmitted m b := by
  obtain ⟨hp,_,hb⟩ := h
  exact ⟨by omega,hm,by omega⟩

theorem seed_post_none {T : Type} (n b : Nat) (w z : T) :
    seedPost n b w z none ↔ ¬ seedAdmitted n b := Iff.rfl

theorem seed_post_length {T : Type} (n b : Nat) (w z : T) (s : alloc.vec.Vec T)
    (h : seedPost n b w z (some s)) : s.length = n := h.2.1

theorem seed_post_selected {T : Type} (n b : Nat) (w z : T) (s : alloc.vec.Vec T)
    (h : seedPost n b w z (some s)) : s.val[b]? = some w := by
  have hv := h.2.2 b h.1.2.2
  simpa [seedAt] using hv

theorem seed_post_other {T : Type} (n b j : Nat) (w z : T) (s : alloc.vec.Vec T)
    (h : seedPost n b w z (some s)) (hj : j < n) (hn : j ≠ b) : s.val[j]? = some z := by
  simpa [seedAt,hn] using h.2.2 j hj

theorem seed_post_weight_unique {T : Type} (n b j : Nat) (w z : T) (s : alloc.vec.Vec T)
    (h : seedPost n b w z (some s)) (hj : j < n) (hn : w ≠ z)
    (hw : s.val[j]? = some w) : j = b := by
  have he := Option.some.inj ((h.2.2 j hj).symm.trans hw)
  exact (seed_weight_iff b j w z hn).mp he

end AxiomAD.L4Campaign.Closure09
