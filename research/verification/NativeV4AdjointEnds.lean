import NativeV4ReverseArrivals
import NativeV4ExportEvents

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4AdjointEnds
open native_guards AxiomADResearch.NativeV4Admission AxiomADResearch.NativeV4ReverseArrivals
open AxiomADResearch.NativeV4ExportEvents

local instance : Inhabited ActivityRow := ⟨⟨none,none⟩⟩

/-- The endpoint is determined by the register class and reachability, not
    by the allocator or scratch-buffer contents. -/
def endEvent (n inputs r : Nat) (first : Option Usize) : Nat :=
  if r < inputs then 2*n+1 else if first = none then 0 else 2*n-r

def endPost (n inputs r : Nat) (first : Option Usize) (out : Option Usize) : Prop :=
  match out with
  | none => ¬ (inputs ≤ n ∧ n ≤ 1000000 ∧ r < n)
  | some e => inputs ≤ n ∧ n ≤ 1000000 ∧ r < n ∧ e.val = endEvent n inputs r first

theorem adjoint_end_at_spec (n inputs r : Usize) (first : Option Usize) :
    adjoint_end_at n inputs r first ⦃ out => endPost n.val inputs.val r.val first out ⦄ := by
  unfold adjoint_end_at
  split
  next h =>
    have hh : n.val < inputs.val := h
    simp [endPost,show ¬ inputs.val ≤ n.val by omega]
  next h =>
    have hi : inputs.val ≤ n.val := by have hh : ¬ n.val < inputs.val := h; omega
    apply WP.spec_bind (register_count_spec n r)
    intro b hb
    split
    next ht =>
      have hn : n.val ≤ 1000000 ∧ r.val < n.val := by simpa [ht] using hb.symm
      split
      next hlt =>
        have hr : r.val < inputs.val := hlt
        apply WP.spec_mono (export_event_spec n)
        intro out ho
        cases out with
        | none => exact False.elim (by dsimp only at ho; omega)
        | some e => exact ⟨hi,hn.1,hn.2,by simpa [endEvent,hr] using ho.2⟩
      next hge =>
        have hr : ¬ r.val < inputs.val := hge
        cases first with
        | none => simp [endPost,endEvent,hi,hn.1,hn.2,hr]
        | some v =>
          apply WP.spec_mono (reverse_event_spec n r)
          intro out ho
          cases out with
          | none => exact False.elim (by dsimp only at ho; omega)
          | some e => exact ⟨hi,hn.1,hn.2,by simpa [endEvent,hr] using ho.2.2⟩
    next hf =>
      have hn : ¬ (n.val ≤ 1000000 ∧ r.val < n.val) := by cases b <;> simp_all
      simp [endPost,hi,hn]

/-- The processed prefix has exact endpoints; the loop never changes length. -/
def endpointPrefix (last : LastUses) (first : Arrivals) (inputs i : Nat) : Prop :=
  last.length = first.length ∧ ∀ j < i, last.val[j]!.val = endEvent first.length inputs j first.val[j]!

def endpointsPost (last : LastUses) (first : Arrivals) (inputs : Nat) (out : Bool × LastUses) : Prop :=
  out.2.length = last.length ∧
  (out.1 = true ↔ last.length = first.length ∧ inputs ≤ first.length ∧ first.length ≤ 1000000) ∧
  (out.1 = true → endpointPrefix out.2 first inputs first.length)

theorem endpoint_initial (last : LastUses) (first : Arrivals) (inputs : Nat)
    (h : last.length = first.length) : endpointPrefix last first inputs 0 := by
  exact ⟨h,by intro j hj; omega⟩

theorem endpoint_extend (last : LastUses) (first : Arrivals) (inputs i : Nat) (e : Usize)
    (hi : i < first.length) (hp : endpointPrefix last first inputs i)
    (he : e.val = endEvent first.length inputs i first.val[i]!) :
    endpointPrefix (last.setAtNat i e) first inputs (i+1) := by
  refine ⟨by rw [Slice.setAtNat_length,hp.1],?_⟩
  intro j hj
  rw [Slice.getElem!_Nat_setAtNat last i j e (by have := hp.1; omega)]
  by_cases h : j = i
  · subst j; simpa using he
  · rw [ite_eq_right h]
    exact hp.2 j (by omega)

private theorem ends_loop_spec (original last : LastUses) (first : Arrivals) (inputs n i : Usize)
    (ho : original.length = first.length) (hn : n.val = first.length)
    (hi : inputs.val ≤ n.val) (hc : n.val ≤ 1000000)
    (hb : i.val ≤ n.val) (hp : endpointPrefix last first inputs.val i.val) :
    adjoint_ends_loop last first inputs n i ⦃ r => endpointsPost original first inputs.val r ⦄ := by
  unfold adjoint_ends_loop
  apply loop.spec_decr_nat (fun p : LastUses × Usize => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ endpointPrefix p.1 first inputs.val p.2.val)
    _ _ _ ?_ ⟨hb,hp⟩
  rintro ⟨last,i⟩ ⟨hb,hp⟩
  dsimp only at hb hp ⊢
  unfold adjoint_ends_loop.body
  split
  next h =>
    have hlt : i.val < n.val := h
    have hb' : i.val < first.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec first i hb')
    intro v hv
    have hv' : v = first.val[i.val]! := by rw [hv,getElem!_pos first.val i.val hb']
    clear hv
    subst v
    apply WP.spec_bind (adjoint_end_at_spec n inputs i first.val[i.val]!)
    intro o hs
    cases o with
    | none => exact False.elim (hs ⟨hi,hc,hlt⟩)
    | some e =>
      dsimp only at hs ⊢
      have he : e.val = endEvent first.length inputs.val i.val first.val[i.val]! := by rw [← hn]; exact hs.2.2.2
      have hl := hp.1
      apply WP.spec_bind (Slice.update_spec last i e (by omega))
      intro next hnext
      subst next
      have hm : i.val + (1#usize).val ≤ Usize.max := by have := first.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
      intro k hk
      have hk' : k.val = i.val+1 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨⟨by omega,by simpa only [hk',Slice.set] using endpoint_extend last first inputs.val i.val e hb' hp he⟩,by omega⟩
  next h =>
    have hh : ¬ i.val < n.val := h
    have he : i.val = first.length := by omega
    apply (WP.spec_ok _).mpr
    exact ⟨hp.1.trans ho.symm,⟨fun _ => ⟨ho,by omega,by omega⟩,fun _ => rfl⟩,fun _ => by simpa only [he] using hp⟩

private theorem failed (last : LastUses) (first : Arrivals) (inputs : Nat)
    (h : ¬ (last.length = first.length ∧ inputs ≤ first.length ∧ first.length ≤ 1000000)) :
    endpointsPost last first inputs (false,last) := by simp [endpointsPost,h]

theorem adjoint_ends_spec (last : LastUses) (first : Arrivals) (inputs : Usize) :
    adjoint_ends last first inputs ⦃ r => endpointsPost last first inputs.val r ⦄ := by
  unfold adjoint_ends
  dsimp only
  split
  next h =>
    have hh : last.length ≠ first.length := by simpa using h
    exact (WP.spec_ok _).mpr (failed _ _ _ (by omega))
  next h =>
    have ho : last.length = first.length := by simpa using h
    split
    next h =>
      have hh : first.length < inputs.val := by simpa using h
      exact (WP.spec_ok _).mpr (failed _ _ _ (by omega))
    next h =>
      have hi : inputs.val ≤ first.length := by simpa using h
      split
      next h =>
        have hh : 1000000 < first.length := by simpa [LIMIT] using h
        exact (WP.spec_ok _).mpr (failed _ _ _ (by omega))
      next h =>
        have hc : first.length ≤ 1000000 := by simpa [LIMIT] using h
        apply WP.spec_bind (export_event_spec (Slice.len first))
        intro o he
        cases o with
        | none => exact False.elim ((show ¬ 1000000 < first.length by omega) (by simpa using he))
        | some e =>
          dsimp only at he ⊢
          apply WP.spec_bind (export_prefix_spec last inputs e)
          rintro ⟨valid,mid⟩ hmid
          have hv : valid = true := hmid.2.1.mpr (by omega)
          change (if valid = true then adjoint_ends_loop mid first inputs (Slice.len first) inputs else ok (false,mid)) ⦃ r => _ ⦄
          rw [ite_eq_left hv]
          have hp : endpointPrefix mid first inputs.val inputs.val := by
            refine ⟨hmid.1.trans ho,?_⟩
            intro j hj
            have hshape := (hmid.2.2.1 hv).2 j (by omega)
            change mid.val[j]! = _ at hshape
            rw [ite_eq_left hj] at hshape
            rw [hshape]
            simpa [endEvent,hj] using he.2
          exact ends_loop_spec last mid first inputs (Slice.len first) inputs ho (by simp) (by simpa using hi) (by simpa using hc) (by simpa using hi) hp

theorem input_end_export (last out : LastUses) (first : Arrivals) (inputs j : Nat)
    (h : endpointsPost last first inputs (true,out)) (hj : j < inputs) :
    out.val[j]!.val = 2*first.length+1 := by
  have hb := (h.2.1.mp rfl).2.1
  have he := (h.2.2 rfl).2 j (by omega)
  simpa [endEvent,hj] using he

theorem reached_end_reverse (last out : LastUses) (first : Arrivals) (inputs j : Nat)
    (h : endpointsPost last first inputs (true,out)) (hi : inputs ≤ j) (hj : j < first.length)
    (hr : reached first j) : out.val[j]!.val = 2*first.length-j := by
  have he := (h.2.2 rfl).2 j hj
  change first.val[j]! ≠ none at hr
  change out.val[j]!.val = _ at he
  rw [he]
  unfold endEvent
  rw [ite_eq_right (show ¬ j < inputs by omega),ite_eq_right hr]

theorem absent_end_zero (last out : LastUses) (first : Arrivals) (inputs j : Nat)
    (h : endpointsPost last first inputs (true,out)) (hi : inputs ≤ j) (hj : j < first.length)
    (hr : ¬ reached first j) : out.val[j]!.val = 0 := by
  have he := (h.2.2 rfl).2 j hj
  have hr' : first.val[j]! = none := by unfold reached at hr; simpa using hr
  change out.val[j]!.val = _ at he
  rw [he]
  unfold endEvent
  rw [ite_eq_right (show ¬ j < inputs by omega),ite_eq_left hr']

open AxiomADResearch.NativeV4GraphActivity (Flags Rows)

/-- A reverse accumulation's destination has already arrived and cannot
    expire until after the contribution at the successor's event. -/
theorem reverse_destination_live (original current : Arrivals) (active : Flags) (rows : Rows)
    (initial last : LastUses) (inputs j k : Nat)
    (hg : graphPost original active rows inputs (true,current))
    (he : endpointsPost initial current inputs (true,last))
    (hk : inputs ≤ k) (hkn : k < rows.length) (hr : reached current k)
    (hedge : edge active rows.val[k]! j) :
    ∃ begin : Usize, current.val[j]! = some begin ∧ begin.val ≤ 2*rows.length-k ∧
      2*rows.length-k < last.val[j]!.val := by
  have hlen : rows.length = original.length := (hg.2.1.mp rfl).1
  have hcur : current.length = original.length := hg.1
  have hjk := edge_prior active rows.val[k]! k j ((hg.2.2 rfl).2.1 k hk hkn) hedge
  obtain ⟨a,hv,ha⟩ := reverse_edge_arrives original current active rows inputs j k hg (by omega) hk hkn hr hedge
  cases hfirst : current.val[j]! with
  | none => rw [hfirst] at hv; contradiction
  | some begin =>
    rw [hfirst] at hv
    have hb : begin.val = a := Option.some.inj hv
    refine ⟨begin,rfl,by omega,?_⟩
    by_cases hji : j < inputs
    · have hlast := input_end_export initial last current inputs j he hji
      omega
    · have hjreach : reached current j := by unfold reached; rw [hfirst]; simp
      have hlast := reached_end_reverse initial last current inputs j he (by omega) (by omega) hjreach
      omega

/-- A reached reverse instruction's output cotangent is live at its own
    reverse event, provided the initial seed events precede reverse work. -/
theorem reverse_source_live (original current : Arrivals) (active : Flags) (rows : Rows)
    (initial last : LastUses) (inputs k : Nat)
    (hg : graphPost original active rows inputs (true,current))
    (he : endpointsPost initial current inputs (true,last))
    (hk : inputs ≤ k) (hkn : k < rows.length) (hr : reached current k)
    (hseed : ∀ e, value original.val[k]! = some e → e ≤ rows.length) :
    ∃ begin : Usize, current.val[k]! = some begin ∧ begin.val < 2*rows.length-k ∧
      2*rows.length-k = last.val[k]!.val := by
  have hlen : rows.length = original.length := (hg.2.1.mp rfl).1
  have hcur : current.length = original.length := hg.1
  cases hfirst : current.val[k]! with
  | none => exact False.elim (hr hfirst)
  | some begin =>
    have hv : value current.val[k]! = some begin.val := by rw [hfirst]; rfl
    have hbefore := arrival_before_reverse original current active rows inputs k begin.val hg (by omega) hk hv hseed
    have hlast := reached_end_reverse initial last current inputs k he hk (by omega) hr
    exact ⟨begin,rfl,hbefore,by omega⟩

end AxiomADResearch.NativeV4AdjointEnds
