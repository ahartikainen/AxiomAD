import NativeV4Admission
import BulkArenaContracts
import ChronologicalArena

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeV4Consequences
open native_guards
open AxiomADResearch.NativeGuards AxiomADResearch.NativeV4Admission
open AxiomADResearch.TypedArenaContracts
open AxiomADResearch.BulkArenaContracts (block)

/-- The guarded count is an exact logical register count, not a wrapped sum. -/
theorem bounded_register_count (inputs ops output : Usize) :
    (do
      let n ← bounded_add inputs ops
      match n with
      | none => ok false
      | some n => prior_reference n output) ⦃ r =>
      r = decide (inputs.val + ops.val ≤ 1000000 ∧ output.val < inputs.val + ops.val) ⦄ := by
  have hadd : bounded_add inputs ops ⦃ o => boundedSpec (inputs.val + ops.val) o ⦄ := by
    obtain ⟨o, ho, hs⟩ := bounded_add_spec inputs ops
    rw [ho]
    exact (WP.spec_ok _).mpr hs
  apply WP.spec_bind hadd
  intro o hs
  cases o with
  | none => simp [Nat.not_le.mpr hs]
  | some n =>
    apply WP.spec_mono (prior_reference_spec n output)
    intro r hr
    simpa [hs.1, hs.2] using hr

/-- An accepted output is a valid register and also witnesses nonempty graph. -/
theorem output_nonempty (count output : Usize) :
    register_count_valid count output ⦃ r =>
      r = true → 0 < count.val ∧ output.val < count.val ∧ count.val ≤ 1000000 ⦄ := by
  apply WP.spec_mono (register_count_spec count output)
  intro r hr ha
  rw [ha] at hr
  have h := of_decide_eq_true hr.symm
  omega

/-- A category member cannot belong to a zero-cardinality category. -/
theorem category_member_nonempty (value levels : U32) :
    category_member value levels ⦃ r => r = true → 0 < levels.val ⦄ := by
  apply WP.spec_mono (category_member_spec value levels)
  intro r hr ha
  rw [ha] at hr
  have h := of_decide_eq_true hr.symm
  omega

/-- In particular, discrete active inputs are always rejected. -/
theorem activity_discrete (active : Bool) :
    activity_valid false active = ok (!active) := by
  cases active <;> rfl

/-- A successful slice endpoint suffices for every element access. -/
theorem layout_index (capacity offset len : Usize) (i : Nat) (hi : i < len.val) :
    ∃ o, layout_end capacity offset len = ok o ∧
      match o with
      | some _ => offset.val + i < capacity.val
      | none => capacity.val < offset.val + len.val := by
  obtain ⟨o, ho, hs⟩ := layout_end_spec capacity offset len
  refine ⟨o, ho, ?_⟩
  cases o with
  | none => rcases hs with h | h <;> omega
  | some e => rcases hs with ⟨h, _, hcap⟩; omega

/-- The exclusive end is greater than the base and is never outside the arena. -/
theorem layout_nonempty (capacity offset len : Usize) :
    ∃ o, layout_end capacity offset len = ok o ∧
      match o with
      | some e => offset.val < e.val ∧ e.val ≤ capacity.val
      | none => len.val = 0 ∨ capacity.val < offset.val + len.val := by
  obtain ⟨o, ho, hs⟩ := layout_end_spec capacity offset len
  refine ⟨o, ho, ?_⟩
  cases o with
  | none => exact hs
  | some e => rcases hs with ⟨h, hpos, hcap⟩; omega

/-- Completeness of the extracted endpoint guard at its mathematical domain. -/
theorem layout_complete (capacity offset len : Usize)
    (hp : 0 < len.val) (hb : offset.val + len.val ≤ capacity.val) :
    ∃ e, layout_end capacity offset len = ok (some e) ∧ e.val = offset.val + len.val := by
  obtain ⟨o, ho, hs⟩ := layout_end_spec capacity offset len
  cases o with
  | none => rcases hs with h | h <;> omega
  | some e => exact ⟨e, ho, hs.1⟩

/-- Failure on every overflowing, out-of-bounds or empty span. -/
theorem layout_reject (capacity offset len : Usize)
    (hbad : len.val = 0 ∨ capacity.val < offset.val + len.val) :
    layout_end capacity offset len = ok none := by
  obtain ⟨o, ho, hs⟩ := layout_end_spec capacity offset len
  cases o with
  | none => exact ho
  | some e => rcases hs with ⟨he,hp,hb⟩; rcases hbad with h | h <;> omega

/-- Bind a checked native span and ordered lifetime to the existing abstract
    half-open arena model, without assuming the arena's bound premise. -/
theorem span_model (capacity offset len previous first last : Usize)
    (hl : lifetime_valid previous first last = ok true) :
    ∃ o, layout_end capacity offset len = ok o ∧
      match o with
      | some _ => valid capacity.val (block offset.val len.val first.val last.val)
      | none => len.val = 0 ∨ capacity.val < offset.val + len.val := by
  have h := lifetime_spec previous first last
  rw [hl] at h
  have ht := of_decide_eq_true ((WP.spec_ok true).mp h).symm
  obtain ⟨o, ho, hs⟩ := layout_end_spec capacity offset len
  refine ⟨o, ho, ?_⟩
  cases o with
  | none => exact hs
  | some e =>
    rcases hs with ⟨he,_,hb⟩
    simp [valid, block]
    omega

/-- Reusing a span after its admitted inclusive expiration satisfies the
    existing pairwise layout contract independently of offsets and widths. -/
theorem reuse_model (aoff aw af al boff bw bf bl : Usize) :
    lifetime_reusable al bf ⦃ r => r = true →
      safePair (block aoff.val aw.val af.val al.val) (block boff.val bw.val bf.val bl.val) ⦄ := by
  apply WP.spec_mono (reusable_spec al bf)
  intro r hr ha
  rw [ha] at hr
  have h := of_decide_eq_true hr.symm
  exact Or.inl (by simp [block]; omega)

/-- Once an expired cell is reused, the stored expiration increases. -/
theorem cell_expiration_monotone (previous first last : Usize)
    (h : first.val ≤ last.val) (hprev : previous.val < first.val) :
    cell_advance (some previous) first last = ok (some last) ∧ previous.val < last.val := by
  rw [cell_advance_spec]
  simp [hprev]
  omega

/-- Same-event aliasing is rejected by the actual transition. -/
theorem cell_same_event_rejected (first last : Usize) :
    cell_advance (some first) first last = ok none := by
  simp [cell_advance_spec]

/-- At every event in the next lifetime, an admitted old cell is dead. -/
theorem cell_previous_dead (previous first last : Usize) (t : Nat)
    (h : previous.val < first.val) (ht : first.val ≤ t) :
    cell_advance (some previous) first last = ok (some last) ∧ previous.val < t := by
  simp [cell_advance_spec,h]
  omega

/-- The matrix guard admits exactly the mathematical row-major extent. -/
theorem matrix_complete (rows cols : Usize) (hr : 0 < rows.val)
    (hb : rows.val * cols.val ≤ 1000000) :
    ∃ n, matrix_extent rows cols = ok (some n) ∧ n.val = rows.val * cols.val := by
  obtain ⟨o,ho,hs⟩ := matrix_extent_spec rows cols
  cases o with
  | none => rcases hs with h | h <;> omega
  | some n => exact ⟨n,ho,hs.1⟩

/-- Every coordinate in the admitted dense matrix has a valid flat index. -/
theorem matrix_index (rows cols : Usize) (i j : Nat)
    (hi : i < rows.val) (hj : j < cols.val) :
    ∃ o, matrix_extent rows cols = ok o ∧
      match o with
      | some n => i * cols.val + j < n.val
      | none => 1000000 < rows.val * cols.val := by
  obtain ⟨o,ho,hs⟩ := matrix_extent_spec rows cols
  refine ⟨o,ho,?_⟩
  cases o with
  | none => rcases hs with h | h <;> omega
  | some n =>
    have he := Nat.mul_le_mul_right cols.val (show i + 1 ≤ rows.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at he
    change i * cols.val + j < n.val
    rw [hs.1]
    omega

/-- The reverse schedule is after all forward events and the seed, bounded
    by twice the register count. This is derived from the extracted event. -/
theorem reverse_event_bounds (count register : Usize) :
    reverse_event count register ⦃ o =>
      match o with
      | some e => count.val < e.val ∧ e.val ≤ 2 * count.val
      | none => 1000000 < count.val ∨ count.val ≤ register.val ⦄ := by
  apply WP.spec_mono (reverse_event_spec count register)
  intro o h
  cases o with
  | none => exact h
  | some e => rcases h with ⟨_,hr,he⟩; omega

/-- Reverse event order is strictly opposite to SSA register order. -/
theorem reverse_event_order (count a b : Usize) (hab : a.val < b.val)
    (ha : count.val ≤ 1000000) (hb : b.val < count.val) :
    (do
      let ea ← reverse_event count a
      let eb ← reverse_event count b
      ok (ea,eb)) ⦃ p =>
      ∃ ea eb : Usize, p = (some ea,some eb) ∧ eb.val < ea.val ⦄ := by
  apply WP.spec_bind (reverse_event_spec count a)
  intro oa h1
  apply WP.spec_bind (reverse_event_spec count b)
  intro ob h2
  cases oa with
  | none => rcases h1 with h | h <;> omega
  | some ea =>
    cases ob with
    | none => rcases h2 with h | h <;> omega
    | some eb =>
      rcases h1 with ⟨_,_,hea⟩
      rcases h2 with ⟨_,_,heb⟩
      apply (WP.spec_ok _).mpr
      exact ⟨ea,eb,rfl,by omega⟩

/-- A successful export is after every successfully emitted reverse event. -/
theorem export_after_reverse (count register : Usize)
    (hc : count.val ≤ 1000000) (hr : register.val < count.val) :
    (do
      let r ← reverse_event count register
      let x ← export_event count
      ok (r,x)) ⦃ p =>
      ∃ r x : Usize, p = (some r,some x) ∧ r.val < x.val ⦄ := by
  apply WP.spec_bind (reverse_event_spec count register)
  intro ro rh
  apply WP.spec_bind (export_event_spec count)
  intro xo xh
  cases ro with
  | none => rcases rh with h | h <;> omega
  | some r =>
    cases xo with
    | none => omega
    | some x =>
      rcases rh with ⟨_,_,re⟩
      rcases xh with ⟨_,xe⟩
      apply (WP.spec_ok _).mpr
      exact ⟨r,x,rfl,by omega⟩

end AxiomADResearch.NativeV4Consequences
