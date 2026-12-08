import NativeV4InitPlan
import NativeV4ReverseLifetimes
import NativeV4ReverseBridge

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeV4ExecutionSchedule
open native_guards AxiomADResearch.NativeV4Initialization AxiomADResearch.NativeV4InitPlan
open AxiomADResearch.NativeV4ArenaLoop
open AxiomADResearch.NativeV4SpanLoop (Cells)
open AxiomADResearch.NativeV4SlotBinding (physicalSpan Slots)
open AxiomADResearch.NativeV4Requirements (Requirements Inverse)
open AxiomADResearch.NativeV4GraphActivity (Flags Rows)
open AxiomADResearch.NativeV4ForwardLifetimes
open AxiomADResearch.NativeV4ReverseLifetimes
open AxiomADResearch.NativeV4ReverseArrivals (Arrivals)
open AxiomADResearch.NativeV4ReadEvents (LastUses)
open AxiomADResearch.NativeV4BuildRequirements (First Words tablePost)
open AxiomADResearch.NativeV4ScheduleBridge

local instance : Inhabited LayoutEntry := ⟨⟨0#usize,0#usize,0#usize,0#usize,0#usize⟩⟩
local instance : Inhabited InitEvent := ⟨⟨0#usize,⟨0#usize,0#usize⟩⟩⟩
local instance : Inhabited ActivityRow := ⟨⟨none,none⟩⟩
local instance : Inhabited PrimalReadKind := ⟨.None⟩

/-- Relative indices into the split arena. Besides the bounds, the contract
    states the exact original address of each endpoint and the source width. -/
def sourcePost (capacity : Nat) (dst src : Span) (r : Bool × Usize × Usize) : Prop :=
  r.2.1.val + src.len.val = r.2.2.val ∧
  if r.1 then r.2.1.val = src.start.val ∧ r.2.2.val ≤ dst.start.val
  else dst.start.val + dst.len.val + r.2.1.val = src.start.val ∧
    r.2.2.val ≤ capacity - (dst.start.val + dst.len.val)

theorem source_range_spec (capacity : Usize) (dst src : Span)
    (hd : validSpan capacity.val dst) (hs : validSpan capacity.val src)
    (hdis : src.start.val + src.len.val ≤ dst.start.val ∨ dst.start.val + dst.len.val ≤ src.start.val) :
    source_range dst src ⦃ r => sourcePost capacity.val dst src r ⦄ := by
  have hcap : capacity.val ≤ Usize.max := by scalar_tac
  have hdst := hd.2
  have hsrc := hs.2
  unfold source_range
  apply WP.spec_bind (Usize.add_spec (x := src.start) (y := src.len) (by omega))
  intro stop hstop
  have he : stop.val = src.start.val + src.len.val := by scalar_tac
  split
  next h =>
    have hb : stop.val ≤ dst.start.val := h
    apply (WP.spec_ok _).mpr
    change src.start.val + src.len.val = stop.val ∧ src.start.val = src.start.val ∧ stop.val ≤ dst.start.val
    exact ⟨he.symm,rfl,hb⟩
  next h =>
    have hn : ¬ stop.val ≤ dst.start.val := h
    have hb : dst.start.val + dst.len.val ≤ src.start.val := by omega
    apply WP.spec_bind (Usize.add_spec (x := dst.start) (y := dst.len) (by omega))
    intro dend hdend
    have hde : dend.val = dst.start.val + dst.len.val := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x := src.start) (y := dend) (by omega))
    intro lo hlo
    apply WP.spec_bind (Usize.sub_spec (x := stop) (y := dend) (by omega))
    intro hi hhi
    apply (WP.spec_ok _).mpr
    change lo.val + src.len.val = hi.val ∧ dst.start.val + dst.len.val + lo.val = src.start.val ∧ hi.val ≤ capacity.val - (dst.start.val + dst.len.val)
    have hl := hlo.1
    have hh := hhi.1
    omega

/-- The selected region is nonempty and represents exactly the original
    source interval, including its endpoint. -/
theorem relative_range_width (capacity : Nat) (dst src : Span) (r : Bool × Usize × Usize)
    (h : sourcePost capacity dst src r) (hs : 0 < src.len.val) :
    r.2.1.val < r.2.2.val ∧ r.2.2.val-r.2.1.val = src.len.val := by
  have hw := h.1
  omega

theorem left_address_exact (capacity : Nat) (dst src : Span) (r : Bool × Usize × Usize)
    (h : sourcePost capacity dst src r) (hl : r.1 = true) :
    r.2.1.val = src.start.val ∧ r.2.2.val = src.start.val+src.len.val ∧ r.2.2.val ≤ dst.start.val := by
  have hleft := h.2
  rw [ite_eq_left hl] at hleft
  exact ⟨hleft.1,by have := h.1; omega,hleft.2⟩

theorem right_address_exact (capacity : Nat) (dst src : Span) (r : Bool × Usize × Usize)
    (h : sourcePost capacity dst src r) (hr : r.1 = false) :
    dst.start.val+dst.len.val+r.2.1.val = src.start.val ∧
    dst.start.val+dst.len.val+r.2.2.val = src.start.val+src.len.val ∧
    r.2.2.val ≤ capacity-(dst.start.val+dst.len.val) := by
  have hright := h.2
  have hn : ¬ r.1 = true := by simp [hr]
  rw [ite_eq_right hn] at hright
  exact ⟨hright.1,by have := h.1; omega,hright.2⟩

/-- The verified reverse scan never drops an earlier forward read. -/
theorem forward_live_after_reverse_scan (initial forward last : LastUses) (rows : Rows)
    (inputs : Nat) (output : Usize) (hf : forwardPost initial rows inputs output (true,forward))
    (firstAdj : Arrivals) (active : Flags) (kinds : Policies)
    (hr : reversePost forward firstAdj active rows kinds inputs (true,last))
    (scratch required : Requirements) (first : First) (widths : Words)
    (ht : tablePost scratch first last widths (true,required))
    (j k : Nat) (hj : j < initial.length) (hk : inputs ≤ k) (hkl : k < rows.length)
    (hread : readsRegister rows.val[k]! j) (begin : Usize) (hfirst : first.val[j]! = some begin)
    (hbirth : begin.val ≤ k) : liveRequirement required j k := by
  have hlen : forward.length = initial.length := hf.1
  have hlen' : last.length = forward.length := hr.1
  have hv := forward_operand_retained initial forward rows inputs output hf j k hj hk hkl hread
  have hv' := reverse_no_shorten forward last firstAdj active rows kinds inputs j hr (by omega)
  exact bounded_read_requirement scratch required first last widths ht j k (by omega) begin hfirst hbirth (by omega)

theorem output_live_after_reverse_scan (initial forward last : LastUses) (rows : Rows)
    (inputs : Nat) (output : Usize) (hf : forwardPost initial rows inputs output (true,forward))
    (firstAdj : Arrivals) (active : Flags) (kinds : Policies)
    (hr : reversePost forward firstAdj active rows kinds inputs (true,last))
    (scratch required : Requirements) (first : First) (widths : Words)
    (ht : tablePost scratch first last widths (true,required)) (begin : Usize)
    (hfirst : first.val[output.val]! = some begin) (hbirth : begin.val ≤ rows.length) :
    liveRequirement required output.val rows.length := by
  have ho := (hf.2.1.mp rfl).2.2.1
  have hlen : forward.length = initial.length := hf.1
  have hlen' : last.length = forward.length := hr.1
  have hv := forward_output_retained initial forward rows inputs output hf
  have hv' := reverse_no_shorten forward last firstAdj active rows kinds inputs output.val hr (by omega)
  exact bounded_read_requirement scratch required first last widths ht _ _ (by omega) begin hfirst hbirth (by omega)

theorem reverse_primal_live (forward last : LastUses) (firstAdj : Arrivals) (active : Flags)
    (rows : Rows) (kinds : Policies) (inputs r j : Nat)
    (hr : reversePost forward firstAdj active rows kinds inputs (true,last))
    (hi : inputs ≤ r) (hk : r < rows.length) (hj : j < forward.length)
    (hread : reverseNeeded firstAdj active rows.val[r]! kinds.val[r]! r j)
    (scratch required : Requirements) (first : First) (widths : Words)
    (ht : tablePost scratch first last widths (true,required)) (begin : Usize)
    (hfirst : first.val[j]! = some begin) (hbirth : begin.val ≤ 2*rows.length-r) :
    liveRequirement required j (2*rows.length-r) := by
  have hlen : last.length = forward.length := hr.1
  have hrows := (hr.2.1.mp rfl).1
  have hv := reverse_operand_retained forward last firstAdj active rows kinds inputs r j hr hi hk hj hread
  exact bounded_read_requirement scratch required first last widths ht j _ (by omega) begin hfirst hbirth (by omega)

/-- Initialization cannot reject an admitted projected allocation plan with
    an in-bounds cursor and a workspace of the admitted capacity. -/
theorem admitted_initialization_success {T : Type _} [Inhabited T] (copy : core.marker.Copy T)
    (original : Cells) (entries : Entries) (init : InitEvents) (a : Slice T)
    (ha : admitted original entries entries.length) (hp : initPrefix init entries entries.length)
    (hlen : a.length = original.length) (cursor event : Usize) (zero : T) (hc : cursor.val ≤ init.length) :
    initialize_due copy a init cursor event zero ⦃ r => ∃ next : Usize,
      r.1 = some next ∧ initPost a init cursor.val event zero r ⦄ := by
  apply WP.spec_mono (initialize_due_spec copy a init cursor event zero)
  rintro ⟨result,b⟩ h
  cases result with
  | none =>
    rcases h.2 with ⟨hbad,_⟩ | ⟨i,_,hi,_,hbad,_⟩
    · omega
    · exact False.elim (hbad (by rw [hlen]; exact admitted_init_valid original entries init ha hp i hi))
  | some next => exact ⟨next,rfl,h⟩

/-- The cursor of a successful earlier initialization run excludes every
    previously due entry from subsequent processing. -/
theorem future_after_cursor {T : Type _} [Inhabited T] (a b : Slice T)
    (init : InitEvents) (cursor : Nat) (event next : Usize) (zero : T)
    (h : initPost a init cursor event zero (some next,b)) (hs : sortedEvents init)
    (k : Nat) (hk : next.val ≤ k) (hb : k < init.length) :
    event.val < init.val[k]!.event.val := by
  have hlo : cursor ≤ next.val := h.2.1
  by_contra hn
  have hle : init.val[k]!.event.val ≤ event.val := by omega
  have hh := (initialized_exact_due a b init cursor event next zero h hs k (by omega) hb).mpr hle
  omega

/-- A later initialization batch cannot erase a previously initialized
    allocation that remains live. This is the cross-round arena reuse/zeroing
    contract: it uses the independently admitted inclusive lifetimes. -/
theorem live_cells_preserved {T : Type _} [Inhabited T] (original : Cells) (entries : Entries)
    (init : InitEvents) (a b : Slice T) (ha : admitted original entries entries.length)
    (hp : initPrefix init entries entries.length) (hlen : a.length = original.length)
    (cursor : Nat) (previous : Usize) (event next : Usize) (zero : T)
    (hinit : initPost a init cursor event zero (some next,b))
    (hcursor : ∀ k, cursor ≤ k → k < init.length → previous.val < init.val[k]!.event.val)
    (i j : Nat) (hi : i < entries.length) (hstart : entries.val[i]!.first.val ≤ previous.val)
    (hlive : event.val ≤ entries.val[i]!.last.val) (hj : inside entries.val[i]! j) :
    b.val[j]! = a.val[j]! := by
  have hbound := (ha i hi).2.1
  have hjb : j < a.length := by unfold inside at hj; omega
  apply untouched_if_not_due a b init cursor event next zero hinit j hjb
  intro k hk hk' hd hcover
  have hke : k < entries.length := by have := hp.1; omega
  have hfuture := hcursor k hk hk'
  rw [(hp.2 k hke).1] at hd hfuture
  rw [(hp.2 k hke).2] at hcover
  have hinside : inside entries.val[k]! j := hcover
  have hik : i < k := by
    by_contra hn
    have hle : k ≤ i := by omega
    by_cases he : k=i
    · subst k; omega
    · have horder := (ha i hi).2.2.2.1 k (by omega)
      omega
  have hoverlap := ((ha k hke).2.2.2.2 j hinside).2 i hik hj
  omega

end AxiomADResearch.NativeV4ExecutionSchedule
