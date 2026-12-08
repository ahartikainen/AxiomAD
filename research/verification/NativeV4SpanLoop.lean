import NativeV4Admission

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4SpanLoop
open native_guards AxiomADResearch.NativeV4Admission

abbrev Cells := Slice (Option Usize)

def reusable (old : Option Usize) (first : Usize) : Prop :=
  match old with
  | none => True
  | some e => e.val < first.val

def ready (cells : Cells) (start stop : Nat) (first : Usize) : Prop :=
  ∀ j, start ≤ j → j < stop → reusable cells.val[j]! first

def spanPrefix (original current : Cells) (start i : Nat) (first last : Usize) : Prop :=
  current.length = original.length ∧ ready original start i first ∧
  ∀ j, j < original.length →
    current.val[j]! = if start ≤ j ∧ j < i then some last else original.val[j]!

def spanPost (original : Cells) (start stop : Nat) (first last : Usize)
    (r : Bool × Cells) : Prop :=
  r.2.length = original.length ∧
  (r.1 = true ↔ start ≤ stop ∧ stop ≤ original.length ∧ ready original start stop first) ∧
  (∀ j, j < original.length → (j < start ∨ stop ≤ j) → r.2.val[j]! = original.val[j]!) ∧
  (r.1 = true → ∀ j, start ≤ j → j < stop → r.2.val[j]! = some last)

theorem reusable_some (e first : Usize) : reusable (some e) first ↔ e.val < first.val := by rfl

theorem reusable_none (first : Usize) : reusable none first := by trivial

theorem cell_ready (o : Option Usize) (first last : Usize) (h : reusable o first) :
    cell_advance o first last = ok (some last) := by
  rw [cell_advance_spec]
  cases o <;> simp_all [reusable]

theorem cell_blocked (o : Option Usize) (first last : Usize) (h : ¬ reusable o first) :
    cell_advance o first last = ok none := by
  rw [cell_advance_spec]
  cases o <;> simp_all [reusable]

theorem prefix_empty (a : Cells) (start : Nat) (first last : Usize) :
    spanPrefix a a start start first last := by
  refine ⟨rfl, ?_, ?_⟩
  · intro j h1 h2; omega
  · intro j hj; simp [show ¬ (start ≤ j ∧ j < start) by omega]

theorem prefix_next (a b : Cells) (start i : Nat) (first last : Usize)
    (hp : spanPrefix a b start i first last) (hstart : start ≤ i) (hi : i < a.length)
    (hr : reusable a.val[i]! first) :
    spanPrefix a (b.setAtNat i (some last)) start (i+1) first last := by
  obtain ⟨hlen,hready,hcells⟩ := hp
  refine ⟨by rw [Slice.setAtNat_length, hlen], ?_, ?_⟩
  · intro j hj hji
    by_cases h : j = i
    · simpa [h] using hr
    · exact hready j hj (by omega)
  · intro j hj
    rw [Slice.getElem!_Nat_setAtNat _ _ _ _ (by omega)]
    by_cases h : j = i
    · subst j; simp [hstart]
    · rw [ite_eq_right h, hcells j hj]
      have he : (start ≤ j ∧ j < i+1) ↔ (start ≤ j ∧ j < i) := by omega
      simp only [he]

theorem span_loop_spec (a b : Cells) (start : Nat) (stop first last i : Usize)
    (hstart : start ≤ i.val) (hi : i.val ≤ stop.val) (hstop : stop.val ≤ a.length)
    (hp : spanPrefix a b start i.val first last) :
    advance_span_loop b stop first last i ⦃ r => spanPost a start stop.val first last r ⦄ := by
  unfold advance_span_loop
  apply loop.spec_decr_nat (fun p : Cells × Usize => stop.val - p.2.val)
    (fun p => start ≤ p.2.val ∧ p.2.val ≤ stop.val ∧ spanPrefix a p.1 start p.2.val first last)
    _ _ _ ?_ ⟨hstart,hi,hp⟩
  rintro ⟨b,i⟩ ⟨hstart,hi,hp⟩
  dsimp only at hstart hi hp
  obtain ⟨hlen,hready,hcells⟩ := hp
  dsimp only
  unfold advance_span_loop.body
  split
  next h =>
    have hlt : i.val < stop.val := h
    have hb : i.val < b.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec b i hb)
    intro o ho
    have ho' : o = a.val[i.val]! := by
      rw [ho, ← getElem!_pos b.val i.val hb, hcells _ (by omega)]
      simp
    rw [ho']
    by_cases hr : reusable a.val[i.val]! first
    · rw [cell_ready _ _ _ hr]
      simp only [bind_ok]
      apply WP.spec_bind (Slice.update_spec b i (some last) hb)
      intro b' h'
      subst b'
      have hmax : i.val + (1#usize).val ≤ Usize.max := by
        have hs := a.property
        scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hmax)
      intro i' hi'
      simp only [WP.spec_ok]
      have hi' : i'.val = i.val + 1 := by simpa using hi'
      have hp' := prefix_next a b start i.val first last ⟨hlen,hready,hcells⟩ hstart (by omega) hr
      exact ⟨⟨by omega,by omega,by simpa only [hi', Slice.set] using hp'⟩,by omega⟩
    · rw [cell_blocked _ _ _ hr]
      simp only [bind_ok, WP.spec_ok]
      refine ⟨hlen, ?_, ?_, by simp⟩
      · simp only [Bool.false_eq_true, false_iff, not_and]
        intro _ _ hall
        exact hr (hall i.val hstart hlt)
      · intro j hj hout
        rw [hcells j hj]
        exact ite_eq_right (by omega)
  next h =>
    have hn : ¬ i.val < stop.val := h
    have he : i.val = stop.val := by omega
    simp only [WP.spec_ok]
    refine ⟨hlen, ?_, ?_, ?_⟩
    · simp [← he, hstart, hready]; exact he ▸ hstop
    · intro j hj hout
      rw [hcells j hj]; exact ite_eq_right (by omega)
    · intro _ j hj hjs
      rw [hcells j (by omega)]; exact ite_eq_left (by omega)

theorem advance_span_spec (a : Cells) (start stop first last : Usize) :
    advance_span a start stop first last ⦃ r => spanPost a start.val stop.val first last r ⦄ := by
  unfold advance_span
  split
  next h =>
    have hh : stop.val < start.val := h
    simp [spanPost, show ¬ start.val ≤ stop.val by omega]
  next h =>
    have hh : start.val ≤ stop.val := Nat.le_of_not_gt (show ¬ stop.val < start.val from h)
    dsimp only
    split
    next h =>
      have hh' : a.length < stop.val := by simpa using h
      simp [spanPost, show ¬ stop.val ≤ a.length by omega]
    next h =>
      have hs : stop.val ≤ a.length := by simp at h; omega
      exact span_loop_spec a a start.val stop first last start (by omega) hh hs (prefix_empty a _ _ _)

end AxiomADResearch.NativeV4SpanLoop
