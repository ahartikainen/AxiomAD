import NativeGuardsProof

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeV4Admission
open native_guards
open AxiomADResearch.NativeGuards

private theorem limit_value : LIMIT.val = 1000000 := by simp [LIMIT]

/-- The event arithmetic fits even the minimum supported machine word. -/
private theorem event_limit : 2000001 ≤ Usize.max := by scalar_tac

theorem prior_reference_spec (count reference : Usize) :
    prior_reference count reference ⦃ r => r = decide (reference.val < count.val) ⦄ := by
  simp [prior_reference]

theorem register_count_spec (count output : Usize) :
    register_count_valid count output ⦃ r => r = decide (count.val ≤ 1000000 ∧ output.val < count.val) ⦄ := by
  unfold register_count_valid
  split <;> simp_all [← limit_value]

theorem vector_width_spec (width : Usize) :
    vector_width_valid width ⦃ r => r = decide (0 < width.val ∧ width.val ≤ 1000000) ⦄ := by
  unfold vector_width_valid
  split <;> simp_all [← limit_value]

theorem category_valid_spec (levels : U32) :
    category_valid levels ⦃ r => r = decide (0 < levels.val) ⦄ := by
  simp [category_valid]

theorem category_member_spec (value levels : U32) :
    category_member value levels ⦃ r => r = decide (value.val < levels.val) ⦄ := by
  simp [category_member]

theorem activity_spec (is_real active : Bool) :
    activity_valid is_real active ⦃ r => r = (!active || is_real) ⦄ := by
  cases active <;> cases is_real <;> simp [activity_valid]

theorem lifetime_spec (previous first last : Usize) :
    lifetime_valid previous first last ⦃ r => r = decide (previous.val ≤ first.val ∧ first.val ≤ last.val) ⦄ := by
  unfold lifetime_valid
  split <;> simp_all

theorem reusable_spec (last first : Usize) :
    lifetime_reusable last first ⦃ r => r = decide (last.val < first.val) ⦄ := by
  simp [lifetime_reusable]

/-- The actual per-cell update either preserves the new expiration or rejects
    a live overlap. This is total over every Option and machine word. -/
theorem cell_advance_spec (previous : Option Usize) (first last : Usize) :
    cell_advance previous first last = ok
      (match previous with
       | none => some last
       | some e => if e.val < first.val then some last else none) := by
  cases previous <;> simp [cell_advance, lifetime_reusable]
  split <;> simp_all

/-- Exact success and rejection contract, including machine addition overflow. -/
theorem layout_end_spec (capacity offset len : Usize) :
    ∃ o, layout_end capacity offset len = ok o ∧
      match o with
      | some e => e.val = offset.val + len.val ∧ 0 < len.val ∧ e.val ≤ capacity.val
      | none => len.val = 0 ∨ capacity.val < offset.val + len.val := by
  have h := Usize.checked_add_bv_spec offset len
  have hc : capacity.val ≤ Usize.max := by scalar_tac
  cases he : Usize.checked_add offset len with
  | none =>
    rw [he] at h
    exact ⟨none, by simp [layout_end, he, Aeneas.Std.lift], Or.inr (by omega)⟩
  | some e =>
    rw [he] at h
    by_cases hz : 0 < len.val
    · by_cases hb : e.val ≤ capacity.val
      · exact ⟨some e, by simp [layout_end, he, Aeneas.Std.lift, hz, hb], h.2.1, hz, hb⟩
      · exact ⟨none, by simp [layout_end, he, Aeneas.Std.lift, hz, hb], Or.inr (by omega)⟩
    · exact ⟨none, by simp [layout_end, he, Aeneas.Std.lift, hz], Or.inl (by omega)⟩

theorem matrix_extent_spec (rows cols : Usize) :
    ∃ o, matrix_extent rows cols = ok o ∧
      match o with
      | some e => e.val = rows.val * cols.val ∧ 0 < rows.val ∧ e.val ≤ 1000000
      | none => rows.val = 0 ∨ 1000000 < rows.val * cols.val := by
  by_cases hz : rows = 0#usize
  · exact ⟨none, by simp [matrix_extent, hz], Or.inl (by simp [hz])⟩
  · obtain ⟨o, ho, hs⟩ := bounded_mul_spec rows cols
    have hp : 0 < rows.val := by scalar_tac
    cases o with
    | none => exact ⟨none, by simp [matrix_extent, hz, ho], Or.inr hs⟩
    | some e => exact ⟨some e, by simp [matrix_extent, hz, ho], hs.1, hp, by rw [hs.1]; exact hs.2⟩

theorem reverse_event_spec (count register : Usize) :
    reverse_event count register ⦃ o =>
      match o with
      | some e => count.val ≤ 1000000 ∧ register.val < count.val ∧ e.val = 2 * count.val - register.val
      | none => 1000000 < count.val ∨ count.val ≤ register.val ⦄ := by
  unfold reverse_event
  split
  next hc =>
    have hcount : count.val ≤ 1000000 := by simpa [limit_value] using hc
    split
    next hr =>
      have hreg : register.val < count.val := hr
      have hm : 2 * count.val ≤ Usize.max := by have := event_limit; omega
      step as ⟨i,hi⟩
      step as ⟨j,hj⟩
      omega
    next hr => simpa using Or.inr (Nat.le_of_not_gt (show ¬ register.val < count.val from hr))
  next hc =>
    simp [limit_value] at hc
    simp [hc]

theorem export_event_spec (count : Usize) :
    export_event count ⦃ o =>
      match o with
      | some e => count.val ≤ 1000000 ∧ e.val = 2 * count.val + 1
      | none => 1000000 < count.val ⦄ := by
  unfold export_event
  split
  next hc =>
    have hcount : count.val ≤ 1000000 := by simpa [limit_value] using hc
    have hm : 2 * count.val + 1 ≤ Usize.max := by have := event_limit; omega
    step as ⟨i,hi⟩
    step as ⟨j,hj⟩
    omega
  next hc => simp [limit_value] at hc; simp [hc]

theorem signed_add_spec (a b : I64) :
    signed_add a b ⦃ o =>
      match o with
      | some z => I64.min ≤ a.val + b.val ∧ a.val + b.val ≤ I64.max ∧ z.val = a.val + b.val
      | none => ¬ (I64.min ≤ a.val + b.val ∧ a.val + b.val ≤ I64.max) ⦄ := by
  have h := I64.checked_add_bv_spec a b
  unfold signed_add
  change (ok (core.num.checked_add_IScalar a b)) ⦃ o =>
    match o with
    | some z => I64.min ≤ a.val + b.val ∧ a.val + b.val ≤ I64.max ∧ z.val = a.val + b.val
    | none => ¬ (I64.min ≤ a.val + b.val ∧ a.val + b.val ≤ I64.max) ⦄
  cases hc : core.num.checked_add_IScalar a b with
  | none => simpa [hc] using h
  | some z => rw [hc] at h; simpa using (show I64.min ≤ a.val + b.val ∧ a.val + b.val ≤ I64.max ∧ z.val = a.val + b.val from ⟨h.1, h.2.1, h.2.2.1⟩)

end AxiomADResearch.NativeV4Admission
