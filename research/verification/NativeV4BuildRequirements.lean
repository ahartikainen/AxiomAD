import NativeV4Admission

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4BuildRequirements
open native_guards AxiomADResearch.NativeV4Admission

abbrev First := Slice (Option Usize)
abbrev Words := Slice Usize
abbrev Requirements := Slice (Option LifetimeRequirement)

/-- A missing first event means no requirement, even if its unused last or
    width cells contain arbitrary words. Present rows must have valid bounds. -/
def rowSpec (first : Option Usize) (last width : Usize) : Option (Option LifetimeRequirement) :=
  match first with
  | none => some none
  | some begin => if begin.val ≤ last.val ∧ 0 < width.val ∧ width.val ≤ 1000000
    then some (some ⟨begin,last,width⟩) else none

theorem requirement_row_spec (first : Option Usize) (last width : Usize) :
    requirement_row first last width ⦃ r => r = rowSpec first last width ⦄ := by
  cases first with
  | none => simp [requirement_row,rowSpec]
  | some begin =>
    simp only [requirement_row,rowSpec]
    split
    next h =>
      have hb : begin.val ≤ last.val := h
      apply WP.spec_bind (vector_width_spec width)
      intro b hb'
      split
      next ht =>
        have hwidth : 0 < width.val ∧ width.val ≤ 1000000 := of_decide_eq_true (hb'.symm.trans ht)
        simp [hb,hwidth]
      next hf =>
        have hwidth : ¬ (0 < width.val ∧ width.val ≤ 1000000) := by
          intro h; exact hf (hb'.trans (decide_eq_true h))
        simp [hb,hwidth]
    next h =>
      have hb : ¬ begin.val ≤ last.val := h
      simp [hb]

def tableRow (first : First) (last widths : Words) (i : Nat) : Option (Option LifetimeRequirement) :=
  rowSpec first.val[i]! last.val[i]! widths.val[i]!

def tableLengths (out : Requirements) (first : First) (last widths : Words) : Prop :=
  out.length = first.length ∧ out.length = last.length ∧ out.length = widths.length

def tablePrefix (out : Requirements) (first : First) (last widths : Words) (i : Nat) : Prop :=
  ∀ j < i, tableRow first last widths j = some out.val[j]!

def tablePost (original : Requirements) (first : First) (last widths : Words) (r : Bool × Requirements) : Prop :=
  r.2.length = original.length ∧
  (r.1 = true ↔ tableLengths original first last widths ∧
    ∀ j < original.length, (tableRow first last widths j).isSome = true) ∧
  (r.1 = true → tablePrefix r.2 first last widths original.length)

theorem table_initial (out : Requirements) (first : First) (last widths : Words) :
    tablePrefix out first last widths 0 := by
  intro j hj; omega

theorem table_extend (out : Requirements) (first : First) (last widths : Words) (i : Nat)
    (row : Option LifetimeRequirement) (hi : i < out.length)
    (hp : tablePrefix out first last widths i) (hrow : tableRow first last widths i = some row) :
    tablePrefix (out.setAtNat i row) first last widths (i+1) := by
  intro j hj
  rw [Slice.getElem!_Nat_setAtNat out i j row hi]
  by_cases he : j = i
  · simpa [he] using hrow
  · rw [ite_eq_right he]; exact hp j (by omega)

private theorem table_loop_spec (original out : Requirements) (first : First) (last widths : Words)
    (i : Usize) (hsize : tableLengths original first last widths) (hlen : out.length = original.length)
    (hi : i.val ≤ original.length) (hp : tablePrefix out first last widths i.val) :
    build_requirements_loop out first last widths i ⦃ r => tablePost original first last widths r ⦄ := by
  unfold build_requirements_loop
  apply loop.spec_decr_nat (fun p : Requirements × Usize => original.length - p.2.val)
    (fun p => p.1.length = original.length ∧ p.2.val ≤ original.length ∧ tablePrefix p.1 first last widths p.2.val)
    _ _ _ ?_ ⟨hlen,hi,hp⟩
  rintro ⟨out,i⟩ ⟨hlen,hi,hp⟩
  dsimp only at hlen hi hp ⊢
  unfold build_requirements_loop.body
  dsimp only
  split
  next h =>
    have hb : i.val < out.length := by simpa using h
    have hf : i.val < first.length := by have := hsize.1; omega
    have hl : i.val < last.length := by have := hsize.2.1; omega
    have hw : i.val < widths.length := by have := hsize.2.2; omega
    apply WP.spec_bind (Slice.index_usize_spec first i hf)
    intro f he
    have he' : f = first.val[i.val]! := by rw [he,getElem!_pos first.val i.val hf]
    clear he; subst f
    apply WP.spec_bind (Slice.index_usize_spec last i hl)
    intro l he
    have he' : l = last.val[i.val]! := by rw [he,getElem!_pos last.val i.val hl]
    clear he; subst l
    apply WP.spec_bind (Slice.index_usize_spec widths i hw)
    intro w he
    have he' : w = widths.val[i.val]! := by rw [he,getElem!_pos widths.val i.val hw]
    clear he; subst w
    apply WP.spec_bind (requirement_row_spec first.val[i.val]! last.val[i.val]! widths.val[i.val]!)
    intro o ho
    change o = tableRow first last widths i.val at ho
    subst o
    cases hrow : tableRow first last widths i.val with
    | none =>
      simp only [WP.spec_ok]
      refine ⟨hlen, ?_, by intro h; cases h⟩
      constructor
      · intro h; cases h
      · intro hall
        have hv := hall.2 i.val (by omega)
        simp [hrow] at hv
    | some row =>
      dsimp only
      apply WP.spec_bind (Slice.update_spec out i row hb)
      intro next hnext
      subst next
      have hm : i.val + (1#usize).val ≤ Usize.max := by have := original.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
      intro next hn
      have hn' : next.val = i.val+1 := by simpa using hn
      simp only [WP.spec_ok]
      refine ⟨⟨by rw [Slice.set,Slice.setAtNat_length,hlen],by omega,?_⟩,by omega⟩
      simpa only [hn',Slice.set] using table_extend out first last widths i.val row hb hp hrow
  next h =>
    have hn : ¬ i.val < out.length := by simpa using h
    have he : i.val = original.length := by omega
    simp only [WP.spec_ok,tablePost,true_iff,true_implies]
    refine ⟨hlen,⟨hsize,?_⟩,?_⟩
    · intro j hj
      have hrow := hp j (by omega)
      simp [hrow]
    · simpa only [he] using hp

theorem build_requirements_spec (out : Requirements) (first : First) (last widths : Words) :
    build_requirements out first last widths ⦃ r => tablePost out first last widths r ⦄ := by
  unfold build_requirements
  dsimp only
  split
  next h =>
    have hn : out.length ≠ first.length := by simpa using h
    simp [tablePost,tableLengths,hn]
  next h =>
    have hf : out.length = first.length := by simpa using h
    split
    next h =>
      have hn : out.length ≠ last.length := by simpa using h
      simp [tablePost,tableLengths,hn]
    next h =>
      have hl : out.length = last.length := by simpa using h
      split
      next h =>
        have hn : out.length ≠ widths.length := by simpa using h
        simp [tablePost,tableLengths,hn]
      next h =>
        have hw : out.length = widths.length := by simpa using h
        exact table_loop_spec out out first last widths _ ⟨hf,hl,hw⟩ rfl (by simp) (by simpa using table_initial out first last widths)

theorem built_absent (original out : Requirements) (first : First) (last widths : Words)
    (h : tablePost original first last widths (true,out)) (i : Nat) (hi : i < original.length)
    (hf : first.val[i]! = none) : out.val[i]! = none := by
  have hr := h.2.2 rfl i hi
  change rowSpec first.val[i]! last.val[i]! widths.val[i]! = some out.val[i]! at hr
  rw [hf] at hr
  exact (Option.some.inj hr).symm

theorem built_present (original out : Requirements) (first : First) (last widths : Words)
    (h : tablePost original first last widths (true,out)) (i : Nat) (hi : i < original.length)
    (begin : Usize) (hf : first.val[i]! = some begin) :
    out.val[i]! = some ⟨begin,last.val[i]!,widths.val[i]!⟩ ∧
      begin.val ≤ last.val[i]!.val ∧ 0 < widths.val[i]!.val ∧ widths.val[i]!.val ≤ 1000000 := by
  have hr := h.2.2 rfl i hi
  change rowSpec first.val[i]! last.val[i]! widths.val[i]! = some out.val[i]! at hr
  rw [hf] at hr
  change (if begin.val ≤ last.val[i]!.val ∧ 0 < widths.val[i]!.val ∧ widths.val[i]!.val ≤ 1000000
    then some (some ⟨begin,last.val[i]!,widths.val[i]!⟩) else none) = some out.val[i]! at hr
  split at hr
  next ht => exact ⟨(Option.some.inj hr).symm,ht⟩
  next hf => contradiction

end AxiomADResearch.NativeV4BuildRequirements
