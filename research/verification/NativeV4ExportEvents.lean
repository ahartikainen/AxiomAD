import NativeV4Admission

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4ExportEvents
open native_guards AxiomADResearch.NativeV4Admission

abbrev LastUses := Slice Usize

def exportShape (a b : LastUses) (inputs : Nat) (event : Usize) : Prop :=
  b.length = a.length ∧ ∀ j < a.length,
    b.val[j]! = if j < inputs then event else a.val[j]!

def exportPost (a : LastUses) (inputs : Nat) (event : Usize) (out : Bool × LastUses) : Prop :=
  out.2.length = a.length ∧ (out.1 = true ↔ inputs ≤ a.length) ∧
  (out.1 = true → exportShape a out.2 inputs event) ∧
  (out.1 = false → out.2 = a)

theorem export_empty (a : LastUses) (event : Usize) : exportShape a a 0 event := by
  refine ⟨rfl, ?_⟩
  intro j hj; simp

theorem export_extend (a b : LastUses) (i : Nat) (event : Usize)
    (hi : i < a.length) (hp : exportShape a b i event) :
    exportShape a (b.setAtNat i event) (i+1) event := by
  obtain ⟨hlen,hcell⟩ := hp
  refine ⟨by rw [Slice.setAtNat_length,hlen], ?_⟩
  intro j hj
  rw [Slice.getElem!_Nat_setAtNat b i j event (by omega)]
  by_cases he : j = i
  · subst j; simp
  · rw [ite_eq_right he,hcell j hj]
    have he' : j < i+1 ↔ j < i := by omega
    simp only [he']

private theorem export_loop_spec (a b : LastUses) (inputs event i : Usize)
    (hi : i.val ≤ inputs.val) (hb : inputs.val ≤ a.length)
    (hp : exportShape a b i.val event) :
    export_prefix_loop b inputs event i ⦃ r => exportShape a r inputs.val event ⦄ := by
  unfold export_prefix_loop
  apply loop.spec_decr_nat (fun p : LastUses × Usize => inputs.val - p.2.val)
    (fun p => p.2.val ≤ inputs.val ∧ exportShape a p.1 p.2.val event)
    _ _ _ ?_ ⟨hi,hp⟩
  rintro ⟨b,i⟩ ⟨hi,hp⟩
  dsimp only at hi hp ⊢
  unfold export_prefix_loop.body
  split
  next h =>
    have hlt : i.val < inputs.val := h
    have hl := hp.1
    have hib : i.val < b.length := by omega
    apply WP.spec_bind (Slice.update_spec b i event hib)
    intro b' h'
    subst b'
    have hm : i.val + (1#usize).val ≤ Usize.max := by have := a.property; scalar_tac
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
    intro next hn
    have hnext : next.val = i.val+1 := by simpa using hn
    simp only [WP.spec_ok]
    exact ⟨⟨by omega,by simpa only [hnext,Slice.set] using export_extend a b i.val event (by omega) hp⟩,by omega⟩
  next h =>
    have hn : ¬ i.val < inputs.val := h
    have he : i.val = inputs.val := by omega
    simp only [WP.spec_ok]
    simpa only [he] using hp

theorem export_prefix_spec (a : LastUses) (inputs event : Usize) :
    export_prefix a inputs event ⦃ out => exportPost a inputs.val event out ⦄ := by
  unfold export_prefix
  dsimp only
  split
  next h =>
    have hb : a.length < inputs.val := by simpa using h
    simp [exportPost,show ¬ inputs.val ≤ a.length by omega]
  next h =>
    have hb : inputs.val ≤ a.length := by simp at h; omega
    apply WP.spec_bind (export_loop_spec a a inputs event 0#usize (by simp) hb (by simpa using export_empty a event))
    intro b hp
    simp [exportPost,hb,hp,hp.1]

theorem exported_input (a b : LastUses) (inputs : Nat) (event : Usize)
    (h : exportPost a inputs event (true,b)) (j : Nat) (hj : j < inputs) :
    b.val[j]! = event := by
  have hb := h.2.1.mp rfl
  have hp := h.2.2.1 rfl
  have hv := hp.2 j (by omega)
  simpa [hj] using hv

theorem exported_noninput_unchanged (a b : LastUses) (inputs : Nat) (event : Usize)
    (h : exportPost a inputs event (true,b)) (j : Nat) (hj : j < a.length) (hn : inputs ≤ j) :
    b.val[j]! = a.val[j]! := by
  have hv := (h.2.2.1 rfl).2 j hj
  simpa [show ¬ j < inputs by omega] using hv

theorem export_after_reverse (n r : Usize) (event finalEvent : Usize)
    (_hn : n.val ≤ 1000000) (_hr : r.val < n.val)
    (hrev : reverse_event n r = ok (some event))
    (hexp : export_event n = ok (some finalEvent)) : event.val < finalEvent.val := by
  have h₁ := reverse_event_spec n r
  rw [hrev] at h₁
  have h₁' := (WP.spec_ok _).mp h₁
  have h₂ := export_event_spec n
  rw [hexp] at h₂
  have h₂' := (WP.spec_ok _).mp h₂
  simp only at h₁' h₂'
  omega

end AxiomADResearch.NativeV4ExportEvents
