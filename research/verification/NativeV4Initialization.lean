import NativeV4Admission

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4Initialization
open native_guards AxiomADResearch.NativeV4Admission

universe u
variable {T : Type u} [Inhabited T]

def validSpan (capacity : Nat) (span : Span) : Prop :=
  0 < span.len.val ∧ span.start.val + span.len.val ≤ capacity

def containsCell (span : Span) (j : Nat) : Prop :=
  span.start.val ≤ j ∧ j < span.start.val + span.len.val

local instance (span : Span) (j : Nat) : Decidable (containsCell span j) := by unfold containsCell; infer_instance

def fillPrefix (a b : Slice T) (value : T) (start i : Nat) : Prop :=
  b.length = a.length ∧ ∀ j < a.length,
    b.val[j]! = if start ≤ j ∧ j < i then value else a.val[j]!

def fillPost (a : Slice T) (span : Span) (value : T) (out : Bool × Slice T) : Prop :=
  out.2.length = a.length ∧ (out.1 = true ↔ validSpan a.length span) ∧
  (out.1 = true → ∀ j < a.length, out.2.val[j]! = if containsCell span j then value else a.val[j]!) ∧
  (out.1 = false → out.2 = a)

theorem fill_initial (a : Slice T) (value : T) (start : Nat) : fillPrefix a a value start start := by
  refine ⟨rfl,?_⟩
  intro j hj; simp [show ¬ (start ≤ j ∧ j < start) by omega]

theorem fill_extend (a b : Slice T) (value : T) (start i : Nat)
    (hi : i < a.length) (hs : start ≤ i) (hp : fillPrefix a b value start i) :
    fillPrefix a (b.setAtNat i value) value start (i+1) := by
  refine ⟨by rw [Slice.setAtNat_length,hp.1],?_⟩
  intro j hj
  rw [Slice.getElem!_Nat_setAtNat _ _ _ _ (by have := hp.1; omega)]
  by_cases he : j = i
  · subst j; simp [hs]
  · rw [ite_eq_right he,hp.2 j hj]
    have heq : (start ≤ j ∧ j < i+1) ↔ (start ≤ j ∧ j < i) := by omega
    simp only [heq]

private theorem fill_loop_spec (a b : Slice T) (value : T) (start : Nat) (stop i : Usize)
    (hs : start ≤ i.val) (hi : i.val ≤ stop.val) (he : stop.val ≤ a.length)
    (hp : fillPrefix a b value start i.val) :
    fill_span_loop b value stop i ⦃ r => fillPrefix a r value start stop.val ⦄ := by
  unfold fill_span_loop
  apply loop.spec_decr_nat (fun p : Slice T × Usize => stop.val-p.2.val)
    (fun p => start ≤ p.2.val ∧ p.2.val ≤ stop.val ∧ fillPrefix a p.1 value start p.2.val)
    _ _ _ ?_ ⟨hs,hi,hp⟩
  rintro ⟨b,i⟩ ⟨hs,hi,hp⟩
  dsimp only at hs hi hp ⊢
  unfold fill_span_loop.body
  split
  next h =>
    have hlt : i.val < stop.val := h
    have hb : i.val < b.length := by have := hp.1; omega
    apply WP.spec_bind (Slice.update_spec b i value hb)
    intro next hn; subst next
    have hm : i.val + (1#usize).val ≤ Usize.max := by have := a.property; scalar_tac
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
    intro k hk
    have hk' : k.val = i.val+1 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨⟨by omega,by omega,by simpa only [hk',Slice.set] using fill_extend a b value start i.val (by omega) hs hp⟩,by omega⟩
  next h =>
    have hn : ¬ i.val < stop.val := h
    have heq : i.val = stop.val := by omega
    exact (WP.spec_ok _).mpr (by simpa only [heq] using hp)

theorem fill_span_spec (copy : core.marker.Copy T) (a : Slice T) (span : Span) (value : T) :
    fill_span copy a span value ⦃ out => fillPost a span value out ⦄ := by
  unfold fill_span
  dsimp only
  obtain ⟨o,ho,h⟩ := layout_end_spec (Slice.len a) span.start span.len
  rw [ho]
  cases o with
  | none =>
    have hn : ¬ validSpan a.length span := by
      change span.len.val = 0 ∨ a.length < span.start.val + span.len.val at h
      unfold validSpan; omega
    simp [fillPost,hn]
  | some stop =>
    have h' : stop.val = span.start.val + span.len.val ∧ 0 < span.len.val ∧ stop.val ≤ a.length := by simpa using h
    simp only [bind_ok]
    apply WP.spec_bind (fill_loop_spec a a value span.start.val stop span.start (by omega) (by omega) h'.2.2 (fill_initial a value _))
    intro out hout
    apply (WP.spec_ok _).mpr
    refine ⟨hout.1,⟨fun _ => ⟨h'.2.1,by omega⟩,fun _ => rfl⟩,?_,?_⟩
    · intro _ j hj
      simpa only [h'.1,containsCell] using hout.2 j hj
    · intro h; cases h

theorem fill_inside (a b : Slice T) (span : Span) (value : T) (j : Nat)
    (h : fillPost a span value (true,b)) (hj : j < a.length) (hc : containsCell span j) :
    b.val[j]! = value := by simpa [hc] using h.2.2.1 rfl j hj

theorem fill_outside (a b : Slice T) (span : Span) (value : T) (j : Nat)
    (h : fillPost a span value (true,b)) (hj : j < a.length) (hc : ¬ containsCell span j) :
    b.val[j]! = a.val[j]! := by simpa [hc] using h.2.2.1 rfl j hj

abbrev InitEvents := Slice InitEvent
local instance : Inhabited InitEvent := ⟨⟨0#usize,⟨0#usize,0#usize⟩⟩⟩

/-- A cell is zeroed iff a processed initialization entry covers it. -/
def covered (init : InitEvents) (cursor i j : Nat) : Prop :=
  ∃ k, cursor ≤ k ∧ k < i ∧ containsCell init.val[k]!.span j

def duePrefix (a b : Slice T) (init : InitEvents) (cursor i : Nat) (event : Usize) (zero : T) : Prop :=
  b.length = a.length ∧
  (∀ k, cursor ≤ k → k < i → init.val[k]!.event.val ≤ event.val ∧ validSpan a.length init.val[k]!.span) ∧
  ∀ j < a.length,
    (covered init cursor i j → b.val[j]! = zero) ∧ (¬ covered init cursor i j → b.val[j]! = a.val[j]!)

/-- Characterize both outcomes, including the state left by a failed due
    span. No ordering assumption is needed for the contiguous-prefix contract. -/
def initPost (a : Slice T) (init : InitEvents) (cursor : Nat) (event : Usize) (zero : T)
    (out : Option Usize × Slice T) : Prop :=
  out.2.length = a.length ∧
  match out.1 with
  | none => (init.length < cursor ∧ out.2 = a) ∨ ∃ i,
      cursor ≤ i ∧ i < init.length ∧ init.val[i]!.event.val ≤ event.val ∧
      ¬ validSpan a.length init.val[i]!.span ∧ duePrefix a out.2 init cursor i event zero
  | some i => cursor ≤ i.val ∧ i.val ≤ init.length ∧ duePrefix a out.2 init cursor i.val event zero ∧
      (i.val = init.length ∨ (i.val < init.length ∧ event.val < init.val[i.val]!.event.val))

theorem due_initial (a : Slice T) (init : InitEvents) (cursor : Nat) (event : Usize) (zero : T) :
    duePrefix a a init cursor cursor event zero := by
  refine ⟨rfl,?_,?_⟩
  · intro k hk hk'; omega
  · intro j _
    exact ⟨fun ⟨k,hk,hk',_⟩ => False.elim (by omega),fun _ => rfl⟩

theorem covered_extend (init : InitEvents) (cursor i j : Nat) (hc : cursor ≤ i) :
    covered init cursor (i+1) j ↔ covered init cursor i j ∨ containsCell init.val[i]!.span j := by
  constructor
  · rintro ⟨k,hk,hk',hspan⟩
    by_cases h : k=i
    · exact Or.inr (by simpa only [h] using hspan)
    · exact Or.inl ⟨k,hk,by omega,hspan⟩
  · rintro (⟨k,hk,hk',hspan⟩ | hspan)
    · exact ⟨k,hk,by omega,hspan⟩
    · exact ⟨i,hc,by omega,hspan⟩

theorem due_extend (a b c : Slice T) (init : InitEvents) (cursor i : Nat) (event : Usize) (zero : T)
    (hc : cursor ≤ i) (hp : duePrefix a b init cursor i event zero)
    (hready : init.val[i]!.event.val ≤ event.val)
    (hfill : fillPost b init.val[i]!.span zero (true,c)) :
    duePrefix a c init cursor (i+1) event zero := by
  have hlen : b.length = a.length := hp.1
  refine ⟨hfill.1.trans hlen,?_,?_⟩
  · intro k hk hk'
    by_cases he : k = i
    · subst k
      exact ⟨hready,by simpa only [hlen] using hfill.2.1.mp rfl⟩
    · exact hp.2.1 k hk (by omega)
  · intro j hj
    have hv := hfill.2.2.1 rfl j (by omega)
    change c.val[j]! = _ at hv
    rw [covered_extend init cursor i j hc]
    by_cases hspan : containsCell init.val[i]!.span j
    · rw [ite_eq_left hspan] at hv
      refine ⟨fun _ => hv,fun h => False.elim (h (Or.inr hspan))⟩
    · rw [ite_eq_right hspan] at hv
      constructor
      · rintro (hold | hh)
        · exact hv.trans ((hp.2.2 j hj).1 hold)
        · exact False.elim (hspan hh)
      · intro hh
        exact hv.trans ((hp.2.2 j hj).2 (fun h => hh (Or.inl h)))

private theorem init_loop_spec (copy : core.marker.Copy T) (a b : Slice T) (init : InitEvents)
    (cursor : Nat) (event : Usize) (zero : T) (i : Usize)
    (hc : cursor ≤ i.val) (hi : i.val ≤ init.length) (hp : duePrefix a b init cursor i.val event zero) :
    initialize_due_loop copy b init event zero i ⦃ r => initPost a init cursor event zero r ⦄ := by
  unfold initialize_due_loop
  apply loop.spec_decr_nat (fun p : Slice T × Usize => init.length-p.2.val)
    (fun p => cursor ≤ p.2.val ∧ p.2.val ≤ init.length ∧ duePrefix a p.1 init cursor p.2.val event zero)
    _ _ _ ?_ ⟨hc,hi,hp⟩
  rintro ⟨b,i⟩ ⟨hc,hi,hp⟩
  dsimp only at hc hi hp ⊢
  unfold initialize_due_loop.body
  dsimp only
  split
  next h =>
    have hlt : i.val < init.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec init i hlt)
    intro entry hentry
    have hentry' : entry = init.val[i.val]! := by rw [hentry,getElem!_pos init.val i.val hlt]
    clear hentry; subst entry
    split
    next hfuture =>
      have hf : event.val < init.val[i.val]!.event.val := hfuture
      exact (WP.spec_ok _).mpr ⟨hp.1,hc,hi,hp,Or.inr ⟨hlt,hf⟩⟩
    next hfuture =>
      have hf : init.val[i.val]!.event.val ≤ event.val := by
        have hh : ¬ event.val < init.val[i.val]!.event.val := hfuture; omega
      apply WP.spec_bind (fill_span_spec copy b init.val[i.val]!.span zero)
      rintro ⟨accepted,c⟩ hfill
      change (if accepted = true then (do let k ← i + 1#usize; ok (cont (c,k)))
        else ok (done (none,c))) ⦃ r => _ ⦄
      split
      next ht =>
        have hfill' : fillPost b init.val[i.val]!.span zero (true,c) := by simpa only [ht] using hfill
        have hm : i.val + (1#usize).val ≤ Usize.max := by have := init.property; scalar_tac
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
        intro k hk
        have hk' : k.val = i.val+1 := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨⟨by omega,by omega,by simpa only [hk'] using due_extend a b c init cursor i.val event zero hc hp hf hfill'⟩,by omega⟩
      next hbad =>
        have hfalse : accepted = false := by cases accepted <;> simp_all
        have he : c = b := hfill.2.2.2 hfalse
        have hb : ¬ validSpan a.length init.val[i.val]!.span := by
          intro h
          exact hbad (hfill.2.1.mpr (by simpa only [hp.1] using h))
        subst c
        exact (WP.spec_ok _).mpr ⟨hp.1,Or.inr ⟨i.val,hc,hlt,hf,hb,hp⟩⟩
  next h =>
    have hn : ¬ i.val < init.length := by simpa using h
    have he : i.val = init.length := by omega
    exact (WP.spec_ok _).mpr ⟨hp.1,hc,hi,hp,Or.inl he⟩

theorem initialize_due_spec (copy : core.marker.Copy T) (a : Slice T) (init : InitEvents)
    (cursor event : Usize) (zero : T) :
    initialize_due copy a init cursor event zero ⦃ out => initPost a init cursor.val event zero out ⦄ := by
  unfold initialize_due
  dsimp only
  split
  next h =>
    have hh : init.length < cursor.val := by simpa using h
    exact (WP.spec_ok _).mpr ⟨rfl,Or.inl ⟨hh,rfl⟩⟩
  next h =>
    have hh : ¬ init.length < cursor.val := by simpa using h
    exact init_loop_spec copy a a init cursor.val event zero cursor (by omega) (by omega) (due_initial a init _ event zero)

def sortedEvents (init : InitEvents) : Prop :=
  ∀ j k, j ≤ k → k < init.length → init.val[j]!.event.val ≤ init.val[k]!.event.val

/-- With the planner's chronological order, success advances past exactly
    the due entries, not merely an arbitrary contiguous prefix. -/
theorem initialized_exact_due (a b : Slice T) (init : InitEvents) (cursor : Nat) (event next : Usize) (zero : T)
    (h : initPost a init cursor event zero (some next,b)) (hs : sortedEvents init)
    (k : Nat) (hk : cursor ≤ k) (hb : k < init.length) :
    k < next.val ↔ init.val[k]!.event.val ≤ event.val := by
  obtain ⟨hlo,hhi,hp,hstop⟩ := h.2
  constructor
  · intro hlt; exact (hp.2.1 k hk hlt).1
  · intro hd
    by_contra hn
    have hle : next.val ≤ k := by omega
    rcases hstop with he | ⟨_,hf⟩
    · omega
    · have horder := hs next.val k hle hb
      omega

theorem initialized_due_cell (a b : Slice T) (init : InitEvents) (cursor : Nat) (event next : Usize) (zero : T)
    (h : initPost a init cursor event zero (some next,b)) (hs : sortedEvents init)
    (k j : Nat) (hk : cursor ≤ k) (hb : k < init.length)
    (hd : init.val[k]!.event.val ≤ event.val) (hcell : containsCell init.val[k]!.span j) :
    b.val[j]! = zero := by
  have hp := h.2.2.2.1
  have hlt := (initialized_exact_due a b init cursor event next zero h hs k hk hb).mpr hd
  have hvalid := (hp.2.1 k hk hlt).2
  have hj : j < a.length := by unfold containsCell at hcell; unfold validSpan at hvalid; omega
  exact (hp.2.2 j hj).1 ⟨k,hk,hlt,hcell⟩

theorem untouched_if_not_due (a b : Slice T) (init : InitEvents) (cursor : Nat) (event next : Usize) (zero : T)
    (h : initPost a init cursor event zero (some next,b)) (j : Nat) (hj : j < a.length)
    (hn : ∀ k, cursor ≤ k → k < init.length → init.val[k]!.event.val ≤ event.val → ¬ containsCell init.val[k]!.span j) :
    b.val[j]! = a.val[j]! := by
  have hp := h.2.2.2.1
  have hb : next.val ≤ init.length := h.2.2.1
  apply (hp.2.2 j hj).2
  rintro ⟨k,hk,hlt,hc⟩
  exact hn k hk (by omega) (hp.2.1 k hk hlt).1 hc

end AxiomADResearch.NativeV4Initialization
