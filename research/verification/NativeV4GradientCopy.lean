import NativeV4Initialization

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4GradientCopy
open native_guards AxiomADResearch.NativeV4Admission AxiomADResearch.NativeV4Initialization

universe u
variable {T : Type u} [Inhabited T]

def validCopy (dstCapacity srcCapacity : Nat) (target source : Span) : Prop :=
  target.len = source.len ∧ validSpan dstCapacity target ∧ validSpan srcCapacity source

def copyPrefix (a b src : Slice T) (target source : Nat) (n : Nat) : Prop :=
  b.length = a.length ∧ ∀ j < a.length,
    b.val[j]! = if target ≤ j ∧ j < target+n then src.val[source+(j-target)]! else a.val[j]!

def copyPost (a src : Slice T) (target source : Span) (r : Bool × Slice T) : Prop :=
  r.2.length = a.length ∧ (r.1 = true ↔ validCopy a.length src.length target source) ∧
  (r.1 = true → copyPrefix a r.2 src target.start.val source.start.val target.len.val) ∧
  (r.1 = false → r.2 = a)

theorem copy_initial (a src : Slice T) (target source : Nat) :
    copyPrefix a a src target source 0 := by
  refine ⟨rfl,?_⟩
  intro j hj; simp

theorem copy_extend (a b src : Slice T) (target source n : Nat)
    (hb : target+n < a.length) (hp : copyPrefix a b src target source n) :
    copyPrefix a (b.setAtNat (target+n) src.val[source+n]!) src target source (n+1) := by
  refine ⟨by rw [Slice.setAtNat_length,hp.1],?_⟩
  intro j hj
  rw [Slice.getElem!_Nat_setAtNat _ _ _ _ (by have := hp.1; omega)]
  by_cases he : j=target+n
  · subst j; simp
  · rw [ite_eq_right he,hp.2 j hj]
    have heq : (target ≤ j ∧ j < target+(n+1)) ↔ (target ≤ j ∧ j < target+n) := by omega
    simp only [heq]

private theorem copy_loop_spec (a b src : Slice T) (target width source i : Usize)
    (ht : target.val+width.val ≤ a.length) (hs : source.val+width.val ≤ src.length)
    (hi : i.val ≤ width.val) (hp : copyPrefix a b src target.val source.val i.val) :
    copy_span_loop b target width src source i ⦃ r => copyPrefix a r src target.val source.val width.val ⦄ := by
  unfold copy_span_loop
  apply loop.spec_decr_nat (fun p : Slice T × Usize => width.val-p.2.val)
    (fun p => p.2.val ≤ width.val ∧ copyPrefix a p.1 src target.val source.val p.2.val)
    _ _ _ ?_ ⟨hi,hp⟩
  rintro ⟨b,i⟩ ⟨hi,hp⟩
  dsimp only at hi hp ⊢
  unfold copy_span_loop.body
  split
  next h =>
    have hw : i.val < width.val := h
    have hsm : source.val+i.val ≤ Usize.max := by have := src.property; scalar_tac
    apply WP.spec_bind (Usize.add_spec (x := source) (y := i) hsm)
    intro si hsi
    have hsi' : si.val = source.val+i.val := by scalar_tac
    have hsb : si.val < src.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec src si hsb)
    intro x hx
    have hx' : x = src.val[si.val]! := by rw [hx,getElem!_pos src.val si.val hsb]
    clear hx; subst x
    have htm : target.val+i.val ≤ Usize.max := by have := a.property; scalar_tac
    apply WP.spec_bind (Usize.add_spec (x := target) (y := i) htm)
    intro ti hti
    have hti' : ti.val = target.val+i.val := by scalar_tac
    have htb : ti.val < b.length := by have := hp.1; omega
    apply WP.spec_bind (Slice.update_spec b ti src.val[si.val]! htb)
    intro next hn; subst next
    have hm : i.val+(1#usize).val ≤ Usize.max := by scalar_tac
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
    intro k hk
    have hk' : k.val = i.val+1 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨⟨by omega,by simpa only [hk',hti',hsi',Slice.set] using copy_extend a b src target.val source.val i.val (by omega) hp⟩,by omega⟩
  next h =>
    have hn : ¬ i.val < width.val := h
    have he : i.val = width.val := by omega
    exact (WP.spec_ok _).mpr (by simpa only [he] using hp)

theorem copy_span_spec (copy : core.marker.Copy T) (a : Slice T) (target : Span)
    (src : Slice T) (source : Span) :
    copy_span copy a target src source ⦃ r => copyPost a src target source r ⦄ := by
  unfold copy_span
  dsimp only
  split
  next h =>
    have hn : target.len ≠ source.len := by simpa using h
    simp [copyPost,validCopy,hn]
  next h =>
    have hv : target.len.val = source.len.val := by simpa using h
    have he : target.len = source.len := by scalar_tac
    obtain ⟨o,ho,h⟩ := layout_end_spec (Slice.len a) target.start target.len
    rw [ho]
    cases o with
    | none =>
      have hn : ¬ validSpan a.length target := by
        change target.len.val = 0 ∨ a.length < target.start.val+target.len.val at h
        unfold validSpan; omega
      simp [core.option.Option.is_none,copyPost,validCopy,hn]
    | some e =>
      have ht : validSpan a.length target := by
        change e.val = target.start.val+target.len.val ∧ 0 < target.len.val ∧ e.val ≤ a.length at h
        exact ⟨h.2.1,by omega⟩
      simp only [bind_ok,core.option.Option.is_none]
      obtain ⟨o,ho,h⟩ := layout_end_spec (Slice.len src) source.start source.len
      rw [ho]
      cases o with
      | none =>
        have hn : ¬ validSpan src.length source := by
          change source.len.val = 0 ∨ src.length < source.start.val+source.len.val at h
          unfold validSpan; omega
        simp [copyPost,validCopy,hn]
      | some e =>
        have hs : validSpan src.length source := by
          change e.val = source.start.val+source.len.val ∧ 0 < source.len.val ∧ e.val ≤ src.length at h
          exact ⟨h.2.1,by omega⟩
        simp only [bind_ok]
        apply WP.spec_bind (copy_loop_spec a a src target.start target.len source.start _ ht.2
          (by rw [he]; exact hs.2) (by simp) (by simpa using copy_initial a src target.start.val source.start.val))
        intro out hout
        apply (WP.spec_ok _).mpr
        exact ⟨hout.1,⟨fun _ => ⟨he,ht,hs⟩,fun _ => rfl⟩,fun _ => hout,by intro h; cases h⟩

theorem copy_inside (a b src : Slice T) (target source : Span) (j : Nat)
    (h : copyPost a src target source (true,b)) (hj : j < target.len.val) :
    b.val[target.start.val+j]! = src.val[source.start.val+j]! := by
  have hv := (h.2.1.mp rfl).2.1
  have hh := (h.2.2.1 rfl).2 (target.start.val+j) (by have := hv.2; omega)
  simpa [show target.start.val+j-target.start.val = j by omega,hj] using hh

theorem copy_outside (a b src : Slice T) (target source : Span) (j : Nat)
    (h : copyPost a src target source (true,b)) (hj : j < a.length)
    (hn : ¬ containsCell target j) : b.val[j]! = a.val[j]! := by
  have hh := (h.2.2.1 rfl).2 j hj
  have hn' : ¬ (target.start.val ≤ j ∧ j < target.start.val+target.len.val) := hn
  simpa only [ite_eq_right hn'] using hh

end AxiomADResearch.NativeV4GradientCopy
