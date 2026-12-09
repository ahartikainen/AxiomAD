import Framing

namespace AxiomADResearch.NativeFramingProof
open Aeneas Aeneas.Std Result ControlFlow framing
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def bodyEnd (s : Slice U8) : Option Nat :=
  if s.length = 0 ∨ 1048576 < s.length then none else
  let last := s.length - 1
  if s.val[last]! ≠ 10#u8 then none else
    some (if 0 < last ∧ s.val[last-1]! = 13#u8 then last-1 else last)

/-- The actual Rust frame admission strips exactly one LF and, when present,
    its immediately preceding CR; it does not trim other bytes. -/
theorem receipt_body_end_spec (s : Slice U8) :
    receipt_body_end s ⦃ r => r.map (·.val) = bodyEnd s ⦄ := by
  unfold receipt_body_end bodyEnd
  apply WP.spec_bind (core.slice.Slice.is_empty_spec s)
  intro empty he
  split
  next h =>
    have hz : s.length = 0 := by simpa [h] using he
    simp [WP.spec_ok,hz]
  next h =>
    have hp : 0 < s.length := Nat.pos_of_ne_zero (fun hz => h ((Iff.of_eq he).mpr hz))
    dsimp only
    split
    next h =>
      have hb : 1048576 < s.length := by simpa using h
      simp [WP.spec_ok,hb]
    next h =>
      have hb : s.length ≤ 1048576 := by simpa using h
      apply WP.spec_bind (Usize.sub_spec (x:=Slice.len s) (y:=1#usize) (by scalar_tac))
      intro last hl
      have hl' : last.val = s.length-1 := by scalar_tac
      have hlast : last.val < s.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec s last hlast)
      intro b hb'
      have hb'' : b = s.val[s.length-1]! := by rw [← hl',getElem!_pos s.val last.val hlast,hb']
      have hguard : ¬ (s.length = 0 ∨ 1048576 < s.length) := by omega
      split
      next h =>
        have hn : s.val[s.length-1]! ≠ 10#u8 := by simpa [← hb''] using h
        simp only [WP.spec_ok,Option.map_none,ite_eq_right hguard,ite_eq_left hn]
      next h =>
        have hbe : b = 10#u8 := by
          by_contra hne
          exact h (by simpa using hne)
        have hn : s.val[s.length-1]! = 10#u8 := hb''.symm.trans hbe
        have hn' : ¬ s.val[s.length-1]! ≠ 10#u8 := by exact not_not_intro hn
        split
        next h =>
          have hpos : 0 < last.val := by simpa using h
          apply WP.spec_bind (Usize.sub_spec (x:=last) (y:=1#usize) (by scalar_tac))
          intro prev hprev
          have hprev' : prev.val = last.val-1 := by scalar_tac
          have hi : prev.val < s.length := by omega
          apply WP.spec_bind (Slice.index_usize_spec s prev hi)
          intro c hc
          have hc' : c = s.val[s.length-1-1]! := by rw [← hl', ← hprev', getElem!_pos s.val prev.val hi,hc]
          split
          next h =>
            have hh : 0 < s.length-1 ∧ s.val[s.length-1-1]! = 13#u8 := ⟨hl' ▸ hpos,hc'.symm.trans h⟩
            simp only [WP.spec_ok,Option.map_some,ite_eq_right hguard,ite_eq_right hn',ite_eq_left hh]
            rw [hprev',hl']
          next h =>
            have hh : ¬ (0 < s.length-1 ∧ s.val[s.length-1-1]! = 13#u8) := fun he => h (hc'.trans he.2)
            simp only [WP.spec_ok,Option.map_some,ite_eq_right hguard,ite_eq_right hn',ite_eq_right hh]
            rw [hl']
        next h =>
          have hz : ¬0 < last.val := by simpa using h
          have hh : ¬ (0 < s.length-1 ∧ s.val[s.length-1-1]! = 13#u8) := by
            intro he
            exact hz (hl'.symm ▸ he.1)
          simp only [WP.spec_ok,Option.map_some,ite_eq_right hguard,ite_eq_right hn',ite_eq_right hh]
          rw [hl']

/-- All scanned bytes before the result are non-space; the result is either
    the very first space or the end of the body. -/
def fieldPost (s : Slice U8) (start stop : Nat) : Prop :=
  start ≤ stop ∧ stop ≤ s.length ∧
  (∀ j, start ≤ j → j < stop → s.val[j]! ≠ 32#u8) ∧
  (stop = s.length ∨ s.val[stop]! = 32#u8)

theorem field_end_loop_spec (s : Slice U8) (start : Nat) (i : Usize)
    (hi : start ≤ i.val ∧ i.val ≤ s.length)
    (hp : ∀ j, start ≤ j → j < i.val → s.val[j]! ≠ 32#u8) :
    field_end_loop s i ⦃ r => fieldPost s start r.val ⦄ := by
  unfold field_end_loop
  apply loop.spec_decr_nat (fun j : Usize => s.length - j.val)
    (fun j => (start ≤ j.val ∧ j.val ≤ s.length) ∧ ∀ k, start ≤ k → k < j.val → s.val[k]! ≠ 32#u8) _ _ _ ?_ ⟨hi,hp⟩
  intro j hj
  obtain ⟨⟨hstart,hend⟩,hp⟩ := hj
  unfold field_end_loop.body
  dsimp only
  split
  next h =>
    have hl : j.val < s.length := h
    apply WP.spec_bind (Slice.index_usize_spec s j hl)
    intro b hb
    have hb' : b = s.val[j.val]! := by rw [hb,getElem!_pos s.val j.val hl]
    split
    next h =>
      simp only [WP.spec_ok]
      exact ⟨hstart,hend,hp,Or.inr (by rwa [← hb'])⟩
    next h =>
      apply WP.spec_bind (Usize.add_spec (x:=j) (y:=1#usize) (by have := s.property; scalar_tac))
      intro next hn
      have hn' : next.val = j.val+1 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨⟨⟨by omega,by omega⟩,?_⟩,by omega⟩
      intro k hk hk'
      by_cases he : k = j.val
      · subst k; rwa [← hb']
      · exact hp k hk (by omega)
  next h =>
    have he : j.val = s.length := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨hstart,hend,hp,Or.inl he⟩

theorem field_end_spec (s : Slice U8) (start : Usize) (h : start.val ≤ s.length) :
    field_end s start ⦃ r => fieldPost s start.val r.val ⦄ := by
  exact field_end_loop_spec s start.val start ⟨Nat.le_refl _,h⟩ (by omega)

theorem field_end_unique (s : Slice U8) (start a b : Nat)
    (ha : fieldPost s start a) (hb : fieldPost s start b) : a = b := by
  rcases ha with ⟨hsa,hal,hpa,hea⟩
  rcases hb with ⟨hsb,hbl,hpb,heb⟩
  by_contra h
  have horder : a < b ∨ b < a := by omega
  rcases horder with hlt | hlt
  · rcases hea with h | h
    · omega
    · exact (hpb a hsa hlt) h
  · rcases heb with h | h
    · omega
    · exact (hpa b hsb hlt) h

end AxiomADResearch.NativeFramingProof
