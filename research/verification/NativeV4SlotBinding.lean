import NativeV4ArenaLoop

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4SlotBinding
open native_guards AxiomADResearch.NativeV4SpanLoop AxiomADResearch.NativeV4ArenaLoop

local instance : Inhabited LayoutEntry := ⟨⟨0#usize,0#usize,0#usize,0#usize,0#usize⟩⟩

abbrev Slots := Slice (Option Span)

def physicalSpan (a : LayoutEntry) : Span := ⟨a.offset,a.len⟩

/-- All supplied register IDs fit the table, were initially unassigned, and
    occur at most once. This specification is independent of the Rust loop. -/
def registersValid (original : Slots) (xs : Entries) (n : Nat) : Prop :=
  ∀ k < n, let r := xs.val[k]!.register.val
    r < original.length ∧ original.val[r]! = none ∧
      ∀ p < k, xs.val[p]!.register.val ≠ r

/-- Every processed record is represented exactly, and no register without
    such a record has changed. -/
def tableExact (original current : Slots) (xs : Entries) (n : Nat) : Prop :=
  ∀ j < original.length,
    (∀ k < n, xs.val[k]!.register.val = j → current.val[j]! = some (physicalSpan xs.val[k]!)) ∧
    ((∀ k < n, xs.val[k]!.register.val ≠ j) → current.val[j]! = original.val[j]!)

def bindingPost (original : Slots) (xs : Entries) (r : Bool × Slots) : Prop :=
  r.2.length = original.length ∧
  (r.1 = true ↔ registersValid original xs xs.length) ∧
  (r.1 = true → tableExact original r.2 xs xs.length)

theorem registers_empty (original : Slots) (xs : Entries) : registersValid original xs 0 := by
  intro k hk; omega

theorem table_empty (original : Slots) (xs : Entries) : tableExact original original xs 0 := by
  intro j hj
  refine ⟨?_,fun _ => rfl⟩
  intro k hk; omega

theorem slot_unassigned_iff (original current : Slots) (xs : Entries) (n j : Nat)
    (h : tableExact original current xs n) (hj : j < original.length) :
    current.val[j]! = none ↔ original.val[j]! = none ∧
      ∀ k < n, xs.val[k]!.register.val ≠ j := by
  obtain ⟨hassigned,hunassigned⟩ := h j hj
  constructor
  · intro hn
    have he : ∀ k < n, xs.val[k]!.register.val ≠ j := by
      intro k hk hr
      rw [hassigned k hk hr] at hn
      cases hn
    rw [hunassigned he] at hn
    exact ⟨hn,he⟩
  · rintro ⟨hn,he⟩; rw [hunassigned he,hn]

theorem registers_next (original : Slots) (xs : Entries) (n : Nat)
    (h : registersValid original xs n)
    (hb : xs.val[n]!.register.val < original.length)
    (hn : original.val[xs.val[n]!.register.val]! = none)
    (hd : ∀ p < n, xs.val[p]!.register.val ≠ xs.val[n]!.register.val) :
    registersValid original xs (n+1) := by
  intro k hk
  by_cases he : k = n
  · subst k; exact ⟨hb,hn,hd⟩
  · exact h k (by omega)

theorem table_next (original current : Slots) (xs : Entries) (n : Nat)
    (hlen : current.length = original.length)
    (h : tableExact original current xs n)
    (hb : xs.val[n]!.register.val < original.length)
    (hd : ∀ p < n, xs.val[p]!.register.val ≠ xs.val[n]!.register.val) :
    tableExact original (current.setAtNat xs.val[n]!.register.val (some (physicalSpan xs.val[n]!))) xs (n+1) := by
  intro j hj
  rw [Slice.getElem!_Nat_setAtNat _ _ _ _ (by omega)]
  constructor
  · intro k hk hr
    by_cases he : k = n
    · subst k; exact ite_eq_left hr.symm
    · have hne : j ≠ xs.val[n]!.register.val := by
        intro h'; exact hd k (by omega) (hr.trans h')
      rw [ite_eq_right hne]
      exact (h j hj).1 k (by omega) hr
  · intro hn
    have hne : j ≠ xs.val[n]!.register.val := Ne.symm (hn n (by omega))
    rw [ite_eq_right hne]
    exact (h j hj).2 (fun k hk => hn k (by omega))

private theorem bind_loop_spec (original current : Slots) (xs : Entries) (i : Usize)
    (hlen : current.length = original.length) (hi : i.val ≤ xs.length)
    (hv : registersValid original xs i.val) (ht : tableExact original current xs i.val) :
    bind_layout_slots_loop current xs i ⦃ r => bindingPost original xs r ⦄ := by
  unfold bind_layout_slots_loop
  apply loop.spec_decr_nat (fun p : Slots × Usize => xs.length - p.2.val)
    (fun p => p.1.length = original.length ∧ p.2.val ≤ xs.length ∧
      registersValid original xs p.2.val ∧ tableExact original p.1 xs p.2.val)
    _ _ _ ?_ ⟨hlen,hi,hv,ht⟩
  rintro ⟨current,i⟩ ⟨hlen,hi,hv,ht⟩
  dsimp only at hlen hi hv ht ⊢
  unfold bind_layout_slots_loop.body
  dsimp only
  split
  next h =>
    have hix : i.val < xs.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec xs i hix)
    intro a he
    have he' : a = xs.val[i.val]! := by rw [he, getElem!_pos xs.val i.val hix]
    clear he
    subst a
    split
    next hbad =>
      have hb : current.length ≤ xs.val[i.val]!.register.val := by simpa using hbad
      simp only [WP.spec_ok]
      refine ⟨hlen, ?_, by simp⟩
      constructor
      · intro h; cases h
      · intro hall
        have hb' := (hall i.val hix).1
        exfalso; omega
    next hgood =>
      have hb : xs.val[i.val]!.register.val < current.length := by
        have hh : ¬ current.length ≤ xs.val[i.val]!.register.val := by simpa using hgood
        omega
      apply WP.spec_bind (Slice.index_usize_spec current xs.val[i.val]!.register hb)
      intro o ho
      have ho' : o = current.val[xs.val[i.val]!.register.val]! := by
        rw [ho, getElem!_pos current.val xs.val[i.val]!.register.val hb]
      clear ho
      subst o
      split
      next hsome =>
        simp only [WP.spec_ok]
        refine ⟨hlen, ?_, by simp⟩
        constructor
        · intro h; cases h
        · intro hall
          have hnone := (slot_unassigned_iff original current xs i.val _ ht (by omega)).mpr
            ⟨(hall i.val hix).2.1,(hall i.val hix).2.2⟩
          rw [hnone] at hsome
          cases hsome
      next hnone =>
        have hnone' : current.val[xs.val[i.val]!.register.val]! = none := by
          cases hh : current.val[xs.val[i.val]!.register.val]! <;>
            simp_all [core.option.Option.is_some]
        obtain ⟨ho,hd⟩ := (slot_unassigned_iff original current xs i.val _ ht (by omega)).mp hnone'
        apply WP.spec_bind (Slice.update_spec current xs.val[i.val]!.register
          (some (physicalSpan xs.val[i.val]!)) hb)
        intro next hn
        subst next
        have hmax : i.val + (1#usize).val ≤ Usize.max := by
          have := xs.property; scalar_tac
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hmax)
        intro i' hi'
        simp only [WP.spec_ok]
        have hin : i'.val = i.val + 1 := by simpa using hi'
        refine ⟨⟨by rw [Slice.set,Slice.setAtNat_length,hlen],by omega,?_,?_⟩,by omega⟩
        · rw [hin]; exact registers_next original xs i.val hv (by omega) ho hd
        · rw [hin]; exact table_next original current xs i.val hlen ht (by omega) hd
  next h =>
    have hn : ¬ i.val < xs.length := by simpa using h
    have he : i.val = xs.length := by omega
    simp only [WP.spec_ok]
    refine ⟨hlen, ?_, ?_⟩
    · simp [← he,hv]
    · intro _; simpa only [← he] using ht

theorem bind_layout_slots_spec (original : Slots) (xs : Entries) :
    bind_layout_slots original xs ⦃ r => bindingPost original xs r ⦄ := by
  unfold bind_layout_slots
  apply bind_loop_spec original original xs
  · rfl
  · simp
  · exact registers_empty original xs
  · exact table_empty original xs

def combinedPost (cells : Cells) (slots : Slots) (xs : Entries)
    (r : ArenaValidation × Cells × Slots) : Prop :=
  r.2.1.length = cells.length ∧ r.2.2.length = slots.length ∧
  (r.1 = .Valid ↔ admitted cells xs xs.length ∧ registersValid slots xs xs.length) ∧
  (r.1 = .Valid → expirationSummary cells r.2.1 xs xs.length ∧ tableExact slots r.2.2 xs xs.length)

/-- The actual native entry point used by `pack` verifies the physical
    certificate and constructs the actual table from exactly that certificate.
    No duplicate or out-of-range logical register can be silently overwritten. -/
theorem admit_layout_spec (cells : Cells) (slots : Slots) (xs : Entries) :
    admit_layout cells slots xs ⦃ r => combinedPost cells slots xs r ⦄ := by
  unfold admit_layout
  apply WP.spec_bind (validate_spans_spec cells xs)
  rintro ⟨status,newCells⟩ h
  change (match status with
    | .Valid => do
      let (b,newSlots) ← bind_layout_slots slots xs
      if b then ok (ArenaValidation.Valid,newCells,newSlots)
      else ok (ArenaValidation.InvalidRegisterMapping,newCells,newSlots)
    | .InvalidLayout => ok (ArenaValidation.InvalidLayout,newCells,slots)
    | .LiveOverlap => ok (ArenaValidation.LiveOverlap,newCells,slots)
    | .InvalidRegisterMapping => ok (ArenaValidation.InvalidRegisterMapping,newCells,slots)) ⦃ r => _ ⦄
  cases status
  case Valid =>
    apply WP.spec_bind (bind_layout_slots_spec slots xs)
    rintro ⟨b,newSlots⟩ hs
    change (if b = true then ok (ArenaValidation.Valid,newCells,newSlots)
      else ok (ArenaValidation.InvalidRegisterMapping,newCells,newSlots)) ⦃ r => _ ⦄
    cases b
    · change (ok (ArenaValidation.InvalidRegisterMapping,newCells,newSlots)) ⦃ r => combinedPost cells slots xs r ⦄
      apply (WP.spec_ok _).mpr
      refine ⟨h.1,hs.1,?_,by intro h'; cases h'⟩
      constructor
      · intro h'; cases h'
      · intro h'; have hf := hs.2.1.mpr h'.2; cases hf
    · change (ok (ArenaValidation.Valid,newCells,newSlots)) ⦃ r => combinedPost cells slots xs r ⦄
      apply (WP.spec_ok _).mpr
      refine ⟨h.1,hs.1,?_,fun _ => ⟨h.2.2 rfl,hs.2.2 rfl⟩⟩
      exact ⟨fun _ => ⟨h.2.1.mp rfl,hs.2.1.mp rfl⟩,fun _ => rfl⟩
  all_goals
    apply (WP.spec_ok _).mpr
    refine ⟨h.1,rfl,?_,by intro h'; cases h'⟩
    constructor
    · intro h'; cases h'
    · intro h'; have hf := h.2.1.mpr h'.1; cases hf

/-- A successful admission gives the exact span used by the executor, and
    that span is nonempty and fits the physical scratch arena. -/
theorem admitted_slot_bounds (cells : Cells) (slots : Slots) (xs : Entries) :
    admit_layout cells slots xs ⦃ r => r.1 = .Valid → ∀ k < xs.length,
      let a := xs.val[k]!
      a.register.val < r.2.2.length ∧
      r.2.2.val[a.register.val]! = some (physicalSpan a) ∧
      0 < a.len.val ∧ a.offset.val + a.len.val ≤ r.2.1.length ⦄ := by
  apply WP.spec_mono (admit_layout_spec cells slots xs)
  intro r h hv k hk
  obtain ⟨ha,hr⟩ := h.2.2.1.mp hv
  have hreg := (hr k hk).1
  have ht := (h.2.2.2 hv).2
  obtain ⟨hpos,hcap,_⟩ := ha k hk
  exact ⟨by rw [h.2.1]; exact hreg,(ht _ hreg).1 k hk rfl,hpos,by rw [h.1]; exact hcap⟩

/-- The returned mapping is unique for each logical register. -/
theorem admitted_unique_registers (cells : Cells) (slots : Slots) (xs : Entries) :
    admit_layout cells slots xs ⦃ r => r.1 = .Valid → ∀ i j, i < j → j < xs.length →
      xs.val[i]!.register.val ≠ xs.val[j]!.register.val ⦄ := by
  apply WP.spec_mono (admit_layout_spec cells slots xs)
  intro r h hv i j hij hj
  exact ((h.2.2.1.mp hv).2 j hj).2.2 i hij

/-- No unmentioned register is changed by a successful certificate binding. -/
theorem admitted_unmentioned_unchanged (cells : Cells) (slots : Slots) (xs : Entries) :
    admit_layout cells slots xs ⦃ r => r.1 = .Valid → ∀ j < slots.length,
      (∀ k < xs.length, xs.val[k]!.register.val ≠ j) → r.2.2.val[j]! = slots.val[j]! ⦄ := by
  apply WP.spec_mono (admit_layout_spec cells slots xs)
  intro r h hv j hj hn
  exact ((h.2.2.2 hv).2 j hj).2 hn

/-- Two simultaneously live accepted entries have disjoint physical ranges. -/
theorem admitted_live_disjoint (cells : Cells) (xs : Entries)
    (ha : admitted cells xs xs.length) (i j event : Nat)
    (hij : i < j) (hj : j < xs.length)
    (hiLive : xs.val[i]!.first.val ≤ event ∧ event ≤ xs.val[i]!.last.val)
    (hjLive : xs.val[j]!.first.val ≤ event ∧ event ≤ xs.val[j]!.last.val) :
    xs.val[i]!.offset.val + xs.val[i]!.len.val ≤ xs.val[j]!.offset.val ∨
    xs.val[j]!.offset.val + xs.val[j]!.len.val ≤ xs.val[i]!.offset.val := by
  by_contra hn
  push Not at hn
  have hiPos := (ha i (by omega)).1
  have hjPos := (ha j hj).1
  let k := max xs.val[i]!.offset.val xs.val[j]!.offset.val
  have hi : inside xs.val[i]! k := by unfold inside k; omega
  have hj' : inside xs.val[j]! k := by unfold inside k; omega
  have hlt := ((ha j hj).2.2.2.2 k hj').2 i hij hi
  omega

/-- Crucially, nonaliasing applies to the actual returned register table,
    not merely a separately constructed list of mathematical allocations. -/
theorem admitted_runtime_slots_disjoint (cells : Cells) (slots : Slots) (xs : Entries) :
    admit_layout cells slots xs ⦃ r => r.1 = .Valid → ∀ i j event,
      i < j → j < xs.length →
      xs.val[i]!.first.val ≤ event → event ≤ xs.val[i]!.last.val →
      xs.val[j]!.first.val ≤ event → event ≤ xs.val[j]!.last.val →
      ∀ s t : Span,
        r.2.2.val[xs.val[i]!.register.val]! = some s →
        r.2.2.val[xs.val[j]!.register.val]! = some t →
        s.start.val + s.len.val ≤ t.start.val ∨ t.start.val + t.len.val ≤ s.start.val ⦄ := by
  apply WP.spec_mono (admit_layout_spec cells slots xs)
  intro r h hv i j event hij hj hiF hiL hjF hjL s t hs ht
  obtain ⟨ha,hr⟩ := h.2.2.1.mp hv
  have hi : i < xs.length := by omega
  have htable := (h.2.2.2 hv).2
  have hsi := (htable _ (hr i hi).1).1 i hi rfl
  have htj := (htable _ (hr j hj).1).1 j hj rfl
  rw [hs] at hsi
  rw [ht] at htj
  have hse := Option.some.inj hsi
  have hte := Option.some.inj htj
  subst s
  subst t
  exact admitted_live_disjoint cells xs ha i j event hij hj ⟨hiF,hiL⟩ ⟨hjF,hjL⟩

/-- Overlap at even a single event and cell is enough to reject a certificate. -/
theorem reject_live_overlap (cells : Cells) (slots : Slots) (xs : Entries)
    (i j event cell : Nat) (hij : i < j) (hj : j < xs.length)
    (hiLive : xs.val[i]!.first.val ≤ event ∧ event ≤ xs.val[i]!.last.val)
    (hjLive : xs.val[j]!.first.val ≤ event ∧ event ≤ xs.val[j]!.last.val)
    (hiCell : inside xs.val[i]! cell) (hjCell : inside xs.val[j]! cell) :
    admit_layout cells slots xs ⦃ r => r.1 ≠ .Valid ⦄ := by
  apply WP.spec_mono (admit_layout_spec cells slots xs)
  intro r h hv
  have ha := (h.2.2.1.mp hv).1
  have hlt := ((ha j hj).2.2.2.2 cell hjCell).2 i hij hiCell
  omega

theorem reject_duplicate_register (cells : Cells) (slots : Slots) (xs : Entries)
    (i j : Nat) (hij : i < j) (hj : j < xs.length)
    (he : xs.val[i]!.register.val = xs.val[j]!.register.val) :
    admit_layout cells slots xs ⦃ r => r.1 ≠ .Valid ⦄ := by
  apply WP.spec_mono (admitted_unique_registers cells slots xs)
  intro r h hv
  exact h hv i j hij hj he

theorem reject_out_of_bounds_register (cells : Cells) (slots : Slots) (xs : Entries)
    (k : Nat) (hk : k < xs.length) (hb : slots.length ≤ xs.val[k]!.register.val) :
    admit_layout cells slots xs ⦃ r => r.1 ≠ .Valid ⦄ := by
  apply WP.spec_mono (admit_layout_spec cells slots xs)
  intro r h hv
  have hlt := ((h.2.2.1.mp hv).2 k hk).1
  omega

theorem reject_empty_span (cells : Cells) (slots : Slots) (xs : Entries)
    (k : Nat) (hk : k < xs.length) (hz : xs.val[k]!.len.val = 0) :
    admit_layout cells slots xs ⦃ r => r.1 ≠ .Valid ⦄ := by
  apply WP.spec_mono (admit_layout_spec cells slots xs)
  intro r h hv
  have hp := ((h.2.2.1.mp hv).1 k hk).1
  omega

theorem empty_certificate (cells : Cells) (slots : Slots) (xs : Entries)
    (he : xs.length = 0) :
    admit_layout cells slots xs ⦃ r => r.1 = .Valid ⦄ := by
  apply WP.spec_mono (admit_layout_spec cells slots xs)
  intro r h
  apply h.2.2.1.mpr
  rw [he]
  exact ⟨admitted_empty cells xs,registers_empty slots xs⟩

end AxiomADResearch.NativeV4SlotBinding
