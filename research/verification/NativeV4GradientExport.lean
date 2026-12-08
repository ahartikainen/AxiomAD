import NativeV4GradientCopy

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4GradientExport
open native_guards AxiomADResearch.NativeV4Admission AxiomADResearch.NativeV4Initialization
open AxiomADResearch.NativeV4GradientCopy

universe u
variable {T : Type u} [Inhabited T]
local instance : Inhabited InputSlot := ⟨⟨⟨0#usize,0#usize⟩,none,false⟩⟩
abbrev Inputs := Slice InputSlot

def activeWidth (input : InputSlot) : Nat := if input.active then input.primal.len.val else 0

def inputValid (capacity : Nat) (input : InputSlot) : Prop :=
  input.active = true → 0 < input.primal.len.val ∧
    ∀ source, input.adj = some source → source.len = input.primal.len ∧ validSpan capacity source

def inputAdmitted (dstCapacity srcCapacity cursor : Nat) (input : InputSlot) : Prop :=
  inputValid srcCapacity input ∧ (input.active = true → cursor+input.primal.len.val ≤ dstCapacity)

def inputValue (src : Slice T) (input : InputSlot) (zero : T) (j : Nat) : T :=
  match input.adj with
  | none => zero
  | some source => src.val[source.start.val+j]!

def exportInputPost (a src : Slice T) (input : InputSlot) (cursor : Nat) (zero : T)
    (r : Option Usize × Slice T) : Prop :=
  r.2.length = a.length ∧ (r.1.isSome = true ↔ inputAdmitted a.length src.length cursor input) ∧
  match r.1 with
  | none => r.2 = a
  | some next => next.val = cursor+activeWidth input ∧ ∀ j < a.length,
      r.2.val[j]! = if cursor ≤ j ∧ j < cursor+activeWidth input then
        inputValue src input zero (j-cursor) else a.val[j]!

/-- The actual one-row exporter is total on all descriptors. A rejected row
    leaves the destination unchanged; an inactive row consumes no cells. -/
theorem export_input_spec (copy : core.marker.Copy T) (a src : Slice T) (input : InputSlot)
    (cursor : Usize) (zero : T) :
    export_input copy a src input cursor zero ⦃ r => exportInputPost a src input cursor.val zero r ⦄ := by
  unfold export_input
  dsimp only
  split
  next h =>
    have hactive : input.active = true := h
    obtain ⟨o,ho,hs⟩ := layout_end_spec (Slice.len a) cursor input.primal.len
    rw [ho]
    cases o with
    | none =>
      have hn : input.primal.len.val = 0 ∨ a.length < cursor.val+input.primal.len.val := by simpa using hs
      have bad : ¬ inputAdmitted a.length src.length cursor.val input := by
        intro hv
        have hp := hv.1 hactive
        have hb := hv.2 hactive
        omega
      simp [exportInputPost,bad]
    | some stop =>
      have he : stop.val = cursor.val+input.primal.len.val ∧ 0 < input.primal.len.val ∧ stop.val ≤ a.length := by simpa using hs
      let target : Span := ⟨cursor,input.primal.len⟩
      have ht : validSpan a.length target := ⟨he.2.1,by change cursor.val+input.primal.len.val ≤ a.length; omega⟩
      simp only [bind_ok]
      split
      next ha =>
        have hnone : input.adj = none := ha
        have had : inputAdmitted a.length src.length cursor.val input := by
          refine ⟨?_,fun _ => by omega⟩
          intro _
          refine ⟨he.2.1,?_⟩
          intro source hf; simp [hnone] at hf
        apply WP.spec_bind (fill_span_spec copy a target zero)
        rintro ⟨ok,b⟩ hb
        have hok : ok = true := hb.2.1.mpr ht
        subst ok
        apply (WP.spec_ok _).mpr
        refine ⟨hb.1,by simp [had],?_⟩
        refine ⟨by simp [activeWidth,hactive,he.1],?_⟩
        intro j hj
        simpa [containsCell,target,activeWidth,hactive,inputValue,hnone] using hb.2.2.1 rfl j hj
      next source ha =>
        have hsome : input.adj = some source := ha
        apply WP.spec_bind (copy_span_spec copy a target src source)
        rintro ⟨ok,b⟩ hb
        have hvalid : validCopy a.length src.length target source ↔ inputAdmitted a.length src.length cursor.val input := by
          constructor
          · intro hc
            refine ⟨?_,fun _ => by omega⟩
            intro _
            refine ⟨he.2.1,?_⟩
            intro f hf
            have hf' : f = source := by rw [hsome] at hf; exact (Option.some.inj hf).symm
            subst f
            exact ⟨hc.1.symm,hc.2.2⟩
          · intro hc
            obtain ⟨hl,hs⟩ := (hc.1 hactive).2 source hsome
            exact ⟨hl.symm,ht,hs⟩
        cases ok with
        | false =>
          have hn : ¬ inputAdmitted a.length src.length cursor.val input := by
            intro hh
            have hc := hb.2.1.mpr (hvalid.mpr hh)
            cases hc
          apply (WP.spec_ok _).mpr
          exact ⟨hb.1,by simp [hn],hb.2.2.2 rfl⟩
        | true =>
          have had := hvalid.mp (hb.2.1.mp rfl)
          apply (WP.spec_ok _).mpr
          refine ⟨hb.1,by simp [had],?_⟩
          refine ⟨by simp [activeWidth,hactive,he.1],?_⟩
          intro j hj
          simpa [target,activeWidth,hactive,inputValue,hsome] using (hb.2.2.1 rfl).2 j hj
  next h =>
    have ha : input.active = false := by cases hh : input.active <;> simp_all
    simp [exportInputPost,inputAdmitted,inputValid,activeWidth,ha]

/-- Independent specification: prefix width is the sum of widths of the
    active inputs, irrespective of how their physical slots were allocated. -/
def prefixWidth (inputs : Inputs) : Nat → Nat
  | 0 => 0
  | i+1 => prefixWidth inputs i + activeWidth inputs.val[i]!

theorem prefix_width_step (inputs : Inputs) (i : Nat) :
    prefixWidth inputs (i+1) = prefixWidth inputs i + activeWidth inputs.val[i]! := rfl

theorem prefix_width_mono (inputs : Inputs) (i k : Nat) (h : i ≤ k) :
    prefixWidth inputs i ≤ prefixWidth inputs k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih => rw [prefix_width_step]; omega

def exportPrefix (a b src : Slice T) (inputs : Inputs) (i : Nat) (zero : T) : Prop :=
  b.length = a.length ∧ prefixWidth inputs i ≤ a.length ∧
  (∀ k < i, inputValid src.length inputs.val[k]!) ∧
  (∀ k < i, ∀ j < activeWidth inputs.val[k]!,
    b.val[prefixWidth inputs k+j]! = inputValue src inputs.val[k]! zero j) ∧
  ∀ j, prefixWidth inputs i ≤ j → j < a.length → b.val[j]! = a.val[j]!

def exportPost (a src : Slice T) (inputs : Inputs) (zero : T) (r : Bool × Slice T) : Prop :=
  r.2.length = a.length ∧
  (r.1 = true ↔ prefixWidth inputs inputs.length = a.length ∧
    ∀ k < inputs.length, inputValid src.length inputs.val[k]!) ∧
  (r.1 = true → exportPrefix a r.2 src inputs inputs.length zero)

theorem export_initial (a src : Slice T) (inputs : Inputs) (zero : T) :
    exportPrefix a a src inputs 0 zero := by
  simp [exportPrefix,prefixWidth]

theorem export_extend (a b c src : Slice T) (inputs : Inputs) (i : Nat) (zero : T) (next : Usize)
    (hp : exportPrefix a b src inputs i zero)
    (he : exportInputPost b src inputs.val[i]! (prefixWidth inputs i) zero (some next,c)) :
    exportPrefix a c src inputs (i+1) zero := by
  have hvalid := he.2.1.mp rfl
  have hbound : prefixWidth inputs (i+1) ≤ a.length := by
    rw [prefix_width_step]
    by_cases ha : inputs.val[i]!.active = true
    · have h := hvalid.2 ha
      rw [activeWidth,ite_eq_left ha]
      rw [hp.1] at h
      exact h
    · rw [activeWidth,ite_eq_right ha,Nat.add_zero]
      exact hp.2.1
  refine ⟨he.1.trans hp.1,hbound,?_,?_,?_⟩
  · intro k hk
    by_cases hk' : k=i
    · subst k; exact hvalid.1
    · exact hp.2.2.1 k (by omega)
  · intro k hk j hj
    by_cases hk' : k=i
    · subst k
      have hj' : prefixWidth inputs i+j < b.length := by
        rw [prefix_width_step] at hbound; rw [hp.1]; omega
      have hh := he.2.2.2 (prefixWidth inputs i+j) hj'
      rw [ite_eq_left (show prefixWidth inputs i ≤ prefixWidth inputs i+j ∧ prefixWidth inputs i+j < prefixWidth inputs i+activeWidth inputs.val[i]! by omega)] at hh
      simpa only [show prefixWidth inputs i+j-prefixWidth inputs i = j by omega] using hh
    · have hki : k+1 ≤ i := by omega
      have hmono := prefix_width_mono inputs (k+1) i hki
      rw [prefix_width_step] at hmono
      have hbefore : prefixWidth inputs k+j < prefixWidth inputs i := by omega
      have hj' : prefixWidth inputs k+j < b.length := by rw [hp.1]; have := hp.2.1; omega
      have hh := he.2.2.2 (prefixWidth inputs k+j) hj'
      rw [ite_eq_right (show ¬ (prefixWidth inputs i ≤ prefixWidth inputs k+j ∧ _ ) by omega)] at hh
      exact hh.trans (hp.2.2.2.1 k (by omega) j hj)
  · intro j hj hb
    have hj' : prefixWidth inputs i ≤ j := by rw [prefix_width_step] at hj; omega
    have hh := he.2.2.2 j (by rw [hp.1]; exact hb)
    rw [ite_eq_right (show ¬ (prefixWidth inputs i ≤ j ∧ j < prefixWidth inputs i+activeWidth inputs.val[i]!) by rw [prefix_width_step] at hj; omega)] at hh
    exact hh.trans (hp.2.2.2.2 j hj' hb)

private theorem export_loop_spec (copy : core.marker.Copy T) (a b src : Slice T)
    (inputs : Inputs) (zero : T) (cursor i : Usize) (hi : i.val ≤ inputs.length)
    (hc : cursor.val = prefixWidth inputs i.val) (hp : exportPrefix a b src inputs i.val zero) :
    export_gradient_loop copy b src inputs zero cursor i ⦃ r => exportPost a src inputs zero r ⦄ := by
  unfold export_gradient_loop
  apply loop.spec_decr_nat (fun p : Slice T × Usize × Usize => inputs.length-p.2.2.val)
    (fun p => p.2.2.val ≤ inputs.length ∧ p.2.1.val = prefixWidth inputs p.2.2.val ∧
      exportPrefix a p.1 src inputs p.2.2.val zero)
    _ _ _ ?_ ⟨hi,hc,hp⟩
  rintro ⟨b,cursor,i⟩ ⟨hi,hc,hp⟩
  dsimp only at hi hc hp ⊢
  unfold export_gradient_loop.body
  dsimp only
  split
  next h =>
    have hb : i.val < inputs.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec inputs i hb)
    intro input hx
    have hx' : input = inputs.val[i.val]! := by rw [hx,getElem!_pos inputs.val i.val hb]
    clear hx; subst input
    apply WP.spec_bind (export_input_spec copy b src inputs.val[i.val]! cursor zero)
    rintro ⟨result,c⟩ he
    rw [hc] at he
    cases result with
    | none =>
      have hn : ¬ inputAdmitted b.length src.length (prefixWidth inputs i.val) inputs.val[i.val]! := by
        intro hh; have := he.2.1.mpr hh; cases this
      apply (WP.spec_ok _).mpr
      refine ⟨he.1.trans hp.1,?_,by intro h; cases h⟩
      constructor
      · intro h; cases h
      · rintro ⟨ht,hv⟩
        exfalso
        apply hn
        refine ⟨hv i.val hb,?_⟩
        intro ha
        have hm := prefix_width_mono inputs (i.val+1) inputs.length (by omega)
        rw [prefix_width_step] at hm
        rw [activeWidth,ite_eq_left ha] at hm
        have hlen := hp.1
        omega
    | some next =>
      have hn : next.val = prefixWidth inputs (i.val+1) := by rw [prefix_width_step]; exact he.2.2.1
      have hm : i.val + (1#usize).val ≤ Usize.max := by have := inputs.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
      intro k hk
      have hk' : k.val = i.val+1 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨⟨by omega,by rw [hk',hn],?_⟩,by omega⟩
      simpa only [hk'] using export_extend a b c src inputs i.val zero next hp he
  next h =>
    have hn : ¬ i.val < inputs.length := by simpa using h
    have hi' : i.val = inputs.length := by omega
    apply (WP.spec_ok _).mpr
    refine ⟨hp.1,?_,?_⟩
    · have ht : cursor.val = b.length ↔ prefixWidth inputs inputs.length = a.length := by rw [hc,hi',hp.1]
      have hv : ∀ k < inputs.length, inputValid src.length inputs.val[k]! := by rw [← hi']; exact hp.2.2.1
      change (decide (cursor = b.len) = true) ↔ _
      rw [decide_eq_true_eq]
      constructor
      · intro hh; exact ⟨ht.mp (by scalar_tac),hv⟩
      · intro hh; have hv' := ht.mpr hh.1; scalar_tac
    · intro _; simpa only [hi'] using hp

theorem export_gradient_spec (copy : core.marker.Copy T) (a src : Slice T) (inputs : Inputs) (zero : T) :
    export_gradient copy a src inputs zero ⦃ r => exportPost a src inputs zero r ⦄ := by
  unfold export_gradient
  exact export_loop_spec copy a a src inputs zero _ _ (by simp) (by simp [prefixWidth])
    (by simpa using export_initial a src inputs zero)

theorem exported_input_exact (a b src : Slice T) (inputs : Inputs) (zero : T)
    (h : exportPost a src inputs zero (true,b)) (i j : Nat) (hi : i < inputs.length)
    (hj : j < activeWidth inputs.val[i]!) :
    b.val[prefixWidth inputs i+j]! = inputValue src inputs.val[i]! zero j :=
  (h.2.2 rfl).2.2.2.1 i hi j hj

theorem exported_disconnected_zero (a b src : Slice T) (inputs : Inputs) (zero : T)
    (h : exportPost a src inputs zero (true,b)) (i j : Nat) (hi : i < inputs.length)
    (hj : j < activeWidth inputs.val[i]!) (hn : inputs.val[i]!.adj = none) :
    b.val[prefixWidth inputs i+j]! = zero := by
  rw [exported_input_exact a b src inputs zero h i j hi hj,inputValue,hn]

theorem exported_adjoint_exact (a b src : Slice T) (inputs : Inputs) (zero : T)
    (h : exportPost a src inputs zero (true,b)) (i j : Nat) (hi : i < inputs.length)
    (hj : j < activeWidth inputs.val[i]!) (span : Span) (hs : inputs.val[i]!.adj = some span) :
    b.val[prefixWidth inputs i+j]! = src.val[span.start.val+j]! := by
  rw [exported_input_exact a b src inputs zero h i j hi hj,inputValue,hs]

theorem exported_no_overlap (inputs : Inputs) (i k j l : Nat) (hik : i < k)
    (hj : j < activeWidth inputs.val[i]!) (_hl : l < activeWidth inputs.val[k]!) :
    prefixWidth inputs i+j < prefixWidth inputs k+l := by
  have hm := prefix_width_mono inputs (i+1) k (by omega)
  rw [prefix_width_step] at hm
  omega

/-- Every position in a prefix belongs to one of its nonempty active rows. -/
theorem prefix_covered (inputs : Inputs) (n k : Nat) (hk : k < prefixWidth inputs n) :
    ∃ i < n, ∃ j < activeWidth inputs.val[i]!, k = prefixWidth inputs i+j := by
  induction n with
  | zero => simp [prefixWidth] at hk
  | succ n ih =>
    rw [prefix_width_step] at hk
    by_cases h : k < prefixWidth inputs n
    · obtain ⟨i,hi,j,hj,he⟩ := ih h
      exact ⟨i,by omega,j,hj,he⟩
    · exact ⟨n,by omega,k-prefixWidth inputs n,by omega,by omega⟩

/-- Every published output cell is specified; no old scratch value can leak. -/
theorem exported_every_cell (a b src : Slice T) (inputs : Inputs) (zero : T)
    (h : exportPost a src inputs zero (true,b)) (k : Nat) (hk : k < b.length) :
    ∃ i < inputs.length, ∃ j < activeWidth inputs.val[i]!,
      k = prefixWidth inputs i+j ∧ b.val[k]! = inputValue src inputs.val[i]! zero j := by
  have hw := (h.2.1.mp rfl).1
  have hp := prefix_covered inputs inputs.length k (by rw [hw,← h.1]; exact hk)
  obtain ⟨i,hi,j,hj,he⟩ := hp
  exact ⟨i,hi,j,hj,he,by rw [he]; exact exported_input_exact a b src inputs zero h i j hi hj⟩

theorem exported_no_stale (a a' b b' src : Slice T) (inputs : Inputs) (zero : T)
    (h : exportPost a src inputs zero (true,b)) (h' : exportPost a' src inputs zero (true,b'))
    (k : Nat) (hk : k < b.length) : b.val[k]! = b'.val[k]! := by
  obtain ⟨i,hi,j,hj,he,hv⟩ := exported_every_cell a b src inputs zero h k hk
  rw [hv,he]
  exact (exported_input_exact a' b' src inputs zero h' i j hi hj).symm

theorem exported_source_in_bounds (a b src : Slice T) (inputs : Inputs) (zero : T)
    (h : exportPost a src inputs zero (true,b)) (i j : Nat) (hi : i < inputs.length)
    (hj : j < activeWidth inputs.val[i]!) (span : Span) (hs : inputs.val[i]!.adj = some span) :
    span.start.val+j < src.length := by
  have ha : inputs.val[i]!.active = true := by
    by_contra hn
    rw [activeWidth,ite_eq_right hn] at hj
    omega
  rw [activeWidth,ite_eq_left ha] at hj
  obtain ⟨he,hv⟩ := ((h.2.1.mp rfl).2 i hi ha).2 span hs
  have hb := hv.2
  rw [he] at hb
  omega

end AxiomADResearch.NativeV4GradientExport
