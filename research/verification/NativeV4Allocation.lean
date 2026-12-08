import NativeV4Admission

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeV4Allocation
open native_guards AxiomADResearch.NativeGuards AxiomADResearch.NativeV4Admission

private theorem layout_wp (capacity offset len : Usize) :
    layout_end capacity offset len ⦃ o =>
      match o with
      | some e => e.val = offset.val + len.val ∧ 0 < len.val ∧ e.val ≤ capacity.val
      | none => len.val = 0 ∨ capacity.val < offset.val + len.val ⦄ := by
  obtain ⟨o,ho,hs⟩ := layout_end_spec capacity offset len
  rw [ho]
  exact (WP.spec_ok _).mpr hs

/-- The actual first-fit prefix split returns the exact remainder and
    rejects every empty, oversized, or out-of-arena request. -/
theorem split_span_spec (capacity offset len take : Usize) :
    split_span capacity offset len take ⦃ o =>
      match o with
      | some (next, rest) =>
        0 < take.val ∧ take.val ≤ len.val ∧ offset.val + len.val ≤ capacity.val ∧
          next.val = offset.val + take.val ∧ rest.val = len.val - take.val
      | none => take.val = 0 ∨ len.val < take.val ∨ capacity.val < offset.val + len.val ⦄ := by
  unfold split_span
  apply WP.spec_bind (layout_wp capacity offset len)
  intro o hs
  cases o with
  | none =>
    apply (WP.spec_ok _).mpr
    rcases hs with h | h <;> omega
  | some e =>
    rcases hs with ⟨he,hpos,hcap⟩
    dsimp only
    split
    next ht =>
      have ht' : take.val ≤ len.val := ht
      apply WP.spec_bind (layout_wp capacity offset take)
      intro o ho
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        rcases ho with h | h <;> omega
      | some next =>
        rcases ho with ⟨hn,hp,hb⟩
        dsimp only
        step as ⟨rest,hrest⟩
        omega
    next ht =>
      apply (WP.spec_ok _).mpr
      exact Or.inr (Or.inl (Nat.lt_of_not_ge (show ¬ take.val ≤ len.val from ht)))

/-- Exact, total adjacency and range contract for the extracted coalescer. -/
theorem coalesce_spans_spec (capacity left leftLen right rightLen : Usize) :
    coalesce_spans capacity left leftLen right rightLen ⦃ o =>
      match o with
      | some n => 0 < leftLen.val ∧ 0 < rightLen.val ∧
          right.val = left.val + leftLen.val ∧ right.val + rightLen.val ≤ capacity.val ∧
          n.val = leftLen.val + rightLen.val
      | none => leftLen.val = 0 ∨ rightLen.val = 0 ∨
          right.val ≠ left.val + leftLen.val ∨ capacity.val < right.val + rightLen.val ⦄ := by
  unfold coalesce_spans
  apply WP.spec_bind (layout_wp capacity left leftLen)
  intro o hs
  cases o with
  | none =>
    apply (WP.spec_ok _).mpr
    rcases hs with h | h <;> omega
  | some e =>
    rcases hs with ⟨he,hp,hcap⟩
    dsimp only
    split
    next ht =>
      have hr : e.val = right.val := congrArg (fun w : Usize => w.val) ht
      apply WP.spec_bind (layout_wp capacity right rightLen)
      intro o ho
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        rcases ho with h | h <;> omega
      | some endWord =>
        rcases ho with ⟨hn,hrp,hb⟩
        dsimp only
        step as ⟨n,hs⟩
        omega
    next ht =>
      have hv : e.val ≠ right.val := by
        intro h
        apply ht
        scalar_tac
      apply (WP.spec_ok _).mpr
      omega

/-- Activity is exactly disjunction, not a heuristic derivative filter. -/
theorem binary_activity_spec (left right : Bool) :
    binary_activity left right ⦃ r => r = (left || right) ⦄ := by
  cases left <;> cases right <;> simp [binary_activity]

/-- The last-use update is the exact maximum of the two machine events. -/
theorem retain_until_spec (current event : Usize) :
    retain_until current event ⦃ r => r.val = max current.val event.val ⦄ := by
  unfold retain_until
  split
  next h => simp [Nat.max_eq_right (Nat.le_of_lt (show current.val < event.val from h))]
  next h => simp [Nat.max_eq_left (Nat.le_of_not_gt (show ¬ current.val < event.val from h))]

/-- No slot for inactive registers; active registers receive the old count
    and advance it exactly once. Resource overflow is rejected. -/
theorem next_adjoint_spec (count : Usize) (active : Bool) :
    next_adjoint count active ⦃ o =>
      match o with
      | some (slot, next) =>
        if active then slot = some count ∧ next.val = count.val + 1 ∧ next.val ≤ 1000000
        else slot = none ∧ next = count ∧ count.val ≤ 1000000
      | none => if active then 1000000 ≤ count.val else 1000000 < count.val ⦄ := by
  have hlim : LIMIT.val = 1000000 := by simp [LIMIT]
  unfold next_adjoint
  split
  next ha =>
    have hb : bounded_add count 1#usize ⦃ o => boundedSpec (count.val + (1#usize).val) o ⦄ := by
      obtain ⟨o,ho,hs⟩ := bounded_add_spec count 1#usize
      rw [ho]
      exact (WP.spec_ok _).mpr hs
    apply WP.spec_bind hb
    intro o hs
    cases o with
    | none =>
      apply (WP.spec_ok _).mpr
      simp [boundedSpec] at hs
      omega
    | some next =>
      apply (WP.spec_ok _).mpr
      simp [boundedSpec] at hs
      simp only [true_and]
      omega
  next ha =>
    split
    next h =>
      simp [← hlim]
      exact h
    next h => simp [← hlim, Nat.lt_of_not_ge (show ¬ count.val ≤ LIMIT.val from h)]

/-- Admissible requests cannot be rejected. -/
theorem split_complete (capacity offset len take : Usize)
    (hp : 0 < take.val) (ht : take.val ≤ len.val)
    (hc : offset.val + len.val ≤ capacity.val) :
    split_span capacity offset len take ⦃ o => ∃ next rest, o = some (next, rest) ⦄ := by
  apply WP.spec_mono (split_span_spec capacity offset len take)
  intro o h
  cases o with
  | none => rcases h with h | h | h <;> omega
  | some p => obtain ⟨next,rest⟩ := p; exact ⟨next, rest, rfl⟩

/-- The allocated prefix and remainder cover exactly the old free span. -/
theorem split_partition (capacity offset len take : Usize) :
    split_span capacity offset len take ⦃ o => ∀ next rest,
      o = some (next, rest) → ∀ i : Nat,
      (offset.val ≤ i ∧ i < offset.val + len.val) ↔
        (offset.val ≤ i ∧ i < next.val) ∨ (next.val ≤ i ∧ i < next.val + rest.val) ⦄ := by
  apply WP.spec_mono (split_span_spec capacity offset len take)
  intro o h next rest he i
  subst o
  obtain ⟨hp, ht, hc, hn, hr⟩ := h
  omega

/-- A successful allocation cannot overlap any cell in its own remainder. -/
theorem split_disjoint (capacity offset len take : Usize) :
    split_span capacity offset len take ⦃ o => ∀ next rest,
      o = some (next, rest) → ∀ i : Nat,
      ¬ ((offset.val ≤ i ∧ i < next.val) ∧ (next.val ≤ i ∧ i < next.val + rest.val)) ⦄ := by
  apply WP.spec_mono (split_span_spec capacity offset len take)
  intro o _ next rest _ i
  omega

/-- A request for the entire admitted span leaves no free cells. -/
theorem split_exact_fit (capacity offset len : Usize)
    (hp : 0 < len.val) (hc : offset.val + len.val ≤ capacity.val) :
    split_span capacity offset len len ⦃ o => ∃ next rest,
      o = some (next, rest) ∧ next.val = offset.val + len.val ∧ rest.val = 0 ⦄ := by
  apply WP.spec_mono (split_span_spec capacity offset len len)
  intro o h
  cases o with
  | none => rcases h with h | h | h <;> omega
  | some p =>
    obtain ⟨next,rest⟩ := p
    obtain ⟨_,_,_,hn,hr⟩ := h
    exact ⟨next,rest,rfl,hn,by omega⟩

/-- Two valid adjacent free spans are always merged. -/
theorem coalesce_complete (capacity left leftLen right rightLen : Usize)
    (hp : 0 < leftLen.val) (hq : 0 < rightLen.val)
    (hr : right.val = left.val + leftLen.val)
    (hc : right.val + rightLen.val ≤ capacity.val) :
    coalesce_spans capacity left leftLen right rightLen ⦃ o => ∃ n,
      o = some n ∧ n.val = leftLen.val + rightLen.val ⦄ := by
  apply WP.spec_mono (coalesce_spans_spec capacity left leftLen right rightLen)
  intro o h
  cases o with
  | none => rcases h with h | h | h | h <;> omega
  | some n => exact ⟨n,rfl,h.2.2.2.2⟩

/-- Coalescing preserves precisely the union of the original cell ranges. -/
theorem coalesce_partition (capacity left leftLen right rightLen : Usize) :
    coalesce_spans capacity left leftLen right rightLen ⦃ o => ∀ n,
      o = some n → ∀ i : Nat,
      (left.val ≤ i ∧ i < left.val + n.val) ↔
        (left.val ≤ i ∧ i < left.val + leftLen.val) ∨
        (right.val ≤ i ∧ i < right.val + rightLen.val) ⦄ := by
  apply WP.spec_mono (coalesce_spans_spec capacity left leftLen right rightLen)
  intro o h n he i
  subst o
  obtain ⟨_,_,hr,_,hn⟩ := h
  omega

/-- A successful merge never crosses the arena boundary. -/
theorem coalesce_bounded (capacity left leftLen right rightLen : Usize) :
    coalesce_spans capacity left leftLen right rightLen ⦃ o => ∀ n,
      o = some n → left.val + n.val ≤ capacity.val ⦄ := by
  apply WP.spec_mono (coalesce_spans_spec capacity left leftLen right rightLen)
  intro o h n he
  subst o
  obtain ⟨_,_,hr,hc,hn⟩ := h
  omega

/-- A retained operand remains live for its old uses and the new read. -/
theorem retain_covers_reads (current event : Usize) :
    retain_until current event ⦃ r => current.val ≤ r.val ∧ event.val ≤ r.val ⦄ := by
  apply WP.spec_mono (retain_until_spec current event)
  intro r h
  rw [h]
  exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- Repeated native retention implements the maximum of all observed uses. -/
theorem retain_two_events (current a b : Usize) :
    (do let r ← retain_until current a; retain_until r b) ⦃ r =>
      r.val = max current.val (max a.val b.val) ⦄ := by
  apply WP.spec_bind (retain_until_spec current a)
  intro r hr
  apply WP.spec_mono (retain_until_spec r b)
  intro s hs
  rw [hs, hr, Nat.max_assoc]

/-- A binary output can be inactive exactly when both operands are inactive. -/
theorem binary_inactive (left right : Bool) :
    binary_activity left right ⦃ r => r = false ↔ left = false ∧ right = false ⦄ := by
  apply WP.spec_mono (binary_activity_spec left right)
  intro r h
  cases left <;> cases right <;> simp_all

/-- A valid active register receives a slot, without a gap in the sequence. -/
theorem adjoint_active_slot (count : Usize) (hc : count.val < 1000000) :
    next_adjoint count true ⦃ o => ∃ next,
      o = some (some count, next) ∧ next.val = count.val + 1 ∧ next.val ≤ 1000000 ⦄ := by
  apply WP.spec_mono (next_adjoint_spec count true)
  intro o h
  cases o with
  | none => simp at h; omega
  | some p =>
    obtain ⟨slot,next⟩ := p
    simp at h
    obtain ⟨hs,hn,hb⟩ := h
    exact ⟨next,by rw [hs],hn,hb⟩

/-- An inactive register consumes no adjoint storage, even at capacity. -/
theorem adjoint_inactive_slot (count : Usize) (hc : count.val ≤ 1000000) :
    next_adjoint count false ⦃ o => o = some (none, count) ⦄ := by
  apply WP.spec_mono (next_adjoint_spec count false)
  intro o h
  cases o with
  | none => simp at h; omega
  | some p =>
    obtain ⟨slot,next⟩ := p
    simp at h
    obtain ⟨hs,hn,_⟩ := h
    rw [hs,hn]

/-- At capacity a further active register is rejected, not assigned an alias. -/
theorem adjoint_capacity_reject (count : Usize) (hc : 1000000 ≤ count.val) :
    next_adjoint count true ⦃ o => o = none ⦄ := by
  apply WP.spec_mono (next_adjoint_spec count true)
  intro o h
  cases o with
  | none => rfl
  | some p => obtain ⟨slot,next⟩ := p; simp at h; omega

/-- Every successful consecutive active assignment has a strictly larger slot. -/
theorem adjoint_consecutive_slots (count : Usize) (hc : count.val + 2 ≤ 1000000) :
    (do let o ← next_adjoint count true
        match o with
        | none => ok none
        | some (_, next) => next_adjoint next true) ⦃ o => ∃ slot next,
      o = some (some slot, next) ∧ slot.val = count.val + 1 ∧ next.val = count.val + 2 ⦄ := by
  apply WP.spec_bind (adjoint_active_slot count (by omega))
  intro o h
  obtain ⟨first,he,hf,hb⟩ := h
  subst o
  dsimp only
  apply WP.spec_mono (adjoint_active_slot first (by omega))
  intro o h
  obtain ⟨next,he,hn,_⟩ := h
  exact ⟨first,next,he,hf,by omega⟩

end AxiomADResearch.NativeV4Allocation
