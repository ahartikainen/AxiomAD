import NativeV4ForwardLifetimes
import NativeV4ExportEvents
import NativeV4BuildRequirements
import NativeV4RequiredAdmission

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeV4ScheduleBridge
open native_guards
open AxiomADResearch.NativeV4ReadEvents (LastUses Reads streamPost admitted_read_retained admitted_no_shorten RetentionChain chain_length chain_no_shorten chain_read_retained)
open AxiomADResearch.NativeV4GraphActivity (Rows)
open AxiomADResearch.NativeV4ForwardLifetimes (forwardPost readsRegister forward_operand_retained forward_output_retained)
open AxiomADResearch.NativeV4BuildRequirements (First Words tablePost built_present)
open AxiomADResearch.NativeV4Requirements (Requirements Entries Inverse)
open AxiomADResearch.NativeV4RequiredAdmission
open AxiomADResearch.NativeV4SlotBinding (Slots)
open AxiomADResearch.NativeV4SpanLoop (Cells)

local instance : Inhabited ReadEvent := ⟨⟨0#usize,0#usize⟩⟩
local instance : Inhabited ActivityRow := ⟨⟨none,none⟩⟩

/-- A logical requirement is live exactly on its inclusive interval. -/
def liveRequirement (required : Requirements) (reg event : Nat) : Prop :=
  reg < required.length ∧ ∃ q : LifetimeRequirement, required.val[reg]! = some q ∧
    q.first.val ≤ event ∧ event ≤ q.last.val

/-- The actual requirement constructor preserves both endpoints of a read
    proven to be inside the logical schedule. -/
theorem bounded_read_requirement (initial required : Requirements) (first : First) (last widths : Words)
    (h : tablePost initial first last widths (true,required))
    (reg event : Nat) (hr : reg < last.length) (begin : Usize)
    (hf : first.val[reg]! = some begin) (hb : begin.val ≤ event) (he : event ≤ last.val[reg]!.val) :
    liveRequirement required reg event := by
  have hlen : initial.length = last.length := (h.2.1.mp rfl).1.2.1
  have hlen' : required.length = initial.length := h.1
  have hq := built_present initial required first last widths h reg (by omega) begin hf
  exact ⟨by omega,⟨begin,last.val[reg]!,widths.val[reg]!⟩,hq.1,hb,he⟩

theorem stream_read_live (original last : LastUses) (reads : Reads)
    (hs : streamPost original reads (true,last))
    (initial required : Requirements) (first : First) (widths : Words)
    (ht : tablePost initial first last widths (true,required)) (k : Nat) (hk : k < reads.length)
    (begin : Usize) (hf : first.val[reads.val[k]!.register.val]! = some begin)
    (hb : begin.val ≤ reads.val[k]!.event.val) :
    liveRequirement required reads.val[k]!.register.val reads.val[k]!.event.val := by
  have hr := hs.2.1.mp rfl k hk
  have hlen : last.length = original.length := hs.1
  exact bounded_read_requirement initial required first last widths ht _ _ (by omega) begin hf hb
    (admitted_read_retained original last reads hs k hk)

/-- Applying the reverse read stream cannot shorten any forward lifetime. -/
theorem forward_read_live_after_reverse (initial forward last : LastUses) (rows : Rows)
    (inputs : Nat) (output : Usize) (hf : forwardPost initial rows inputs output (true,forward))
    (reads : Reads) (hr : streamPost forward reads (true,last))
    (scratch required : Requirements) (first : First) (widths : Words)
    (ht : tablePost scratch first last widths (true,required))
    (j k : Nat) (hj : j < initial.length) (hk : inputs ≤ k) (hkl : k < rows.length)
    (hread : readsRegister rows.val[k]! j) (begin : Usize) (hfirst : first.val[j]! = some begin)
    (hbirth : begin.val ≤ k) : liveRequirement required j k := by
  have hlen : forward.length = initial.length := hf.1
  have hlen' : last.length = forward.length := hr.1
  have hv := forward_operand_retained initial forward rows inputs output hf j k hj hk hkl hread
  have hv' := admitted_no_shorten forward last reads hr j (by omega)
  exact bounded_read_requirement scratch required first last widths ht j k (by omega) begin hfirst hbirth (by omega)

theorem output_live_after_reverse (initial forward last : LastUses) (rows : Rows)
    (inputs : Nat) (output : Usize) (hf : forwardPost initial rows inputs output (true,forward))
    (reads : Reads) (hr : streamPost forward reads (true,last))
    (scratch required : Requirements) (first : First) (widths : Words)
    (ht : tablePost scratch first last widths (true,required)) (begin : Usize)
    (hfirst : first.val[output.val]! = some begin) (hbirth : begin.val ≤ rows.length) :
    liveRequirement required output.val rows.length := by
  have ho := (hf.2.1.mp rfl).2.2.1
  have hlen : forward.length = initial.length := hf.1
  have hlen' : last.length = forward.length := hr.1
  have hv := forward_output_retained initial forward rows inputs output hf
  have hv' := admitted_no_shorten forward last reads hr output.val (by omega)
  exact bounded_read_requirement scratch required first last widths ht _ _ (by omega) begin hfirst hbirth (by omega)

theorem exported_requirement_live (original last : LastUses) (inputs : Nat) (event : Usize)
    (he : AxiomADResearch.NativeV4ExportEvents.exportPost original inputs event (true,last))
    (scratch required : Requirements) (first : First) (widths : Words)
    (ht : tablePost scratch first last widths (true,required)) (j : Nat) (hj : j < inputs)
    (begin : Usize) (hfirst : first.val[j]! = some begin) (hbirth : begin.val ≤ event.val) :
    liveRequirement required j event.val := by
  have hlen : last.length = original.length := he.1
  have hi := he.2.1.mp rfl
  have hv := AxiomADResearch.NativeV4ExportEvents.exported_input original last inputs event he j hj
  exact bounded_read_requirement scratch required first last widths ht _ _ (by omega) begin hfirst hbirth (by rw [hv])

/-- Successful native admission returns a bounded physical span for every
    logical read proven live. This is a composition theorem, not a proof of
    the Rust executor's reads/writes or the lowering from the public Op enum. -/
theorem admitted_live_read_slot (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) (j event : Nat) (h : liveRequirement required j event) :
    admit_required_layout required xs inverse cells slots ⦃ r => r.1 = some .Valid →
      ∃ s : Span, j < r.2.2.length ∧ r.2.2.val[j]! = some s ∧
        0 < s.len.val ∧ s.start.val + s.len.val ≤ r.2.1.length ⦄ := by
  obtain ⟨hj,q,hq,_,_⟩ := h
  apply WP.spec_mono (admitted_required_slot required xs inverse cells slots)
  intro r hr hv
  obtain ⟨s,hbound,hs,_,hpos,hcap⟩ := hr hv j hj q hq
  exact ⟨s,hbound,hs,hpos,hcap⟩

theorem admitted_simultaneous_reads_disjoint (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) (i j event : Nat) (hne : i ≠ j)
    (hi : liveRequirement required i event) (hj : liveRequirement required j event) :
    admit_required_layout required xs inverse cells slots ⦃ r => r.1 = some .Valid →
      ∀ s u : Span, r.2.2.val[i]! = some s → r.2.2.val[j]! = some u →
        s.start.val + s.len.val ≤ u.start.val ∨ u.start.val + u.len.val ≤ s.start.val ⦄ := by
  obtain ⟨hi,q,hq,hqf,hql⟩ := hi
  obtain ⟨hj,t,ht,htf,htl⟩ := hj
  apply WP.spec_mono (admitted_required_slots_disjoint required xs inverse cells slots)
  intro r hr hv
  exact hr hv i j event hi hj hne q t hq ht hqf hql htf htl


/-- Read coverage across the actual bounded-batch interface. The existence of
    the chain for the outer Rust planner and its correspondence to executor
    accesses are still separate obligations. -/
theorem batched_read_live (original last : LastUses) (batches : List Reads)
    (hc : RetentionChain original batches last)
    (scratch required : Requirements) (first : First) (widths : Words)
    (ht : tablePost scratch first last widths (true,required))
    (reads : Reads) (hm : reads ∈ batches) (k : Nat) (hk : k < reads.length)
    (begin : Usize) (hf : first.val[reads.val[k]!.register.val]! = some begin)
    (hb : begin.val ≤ reads.val[k]!.event.val) :
    liveRequirement required reads.val[k]!.register.val reads.val[k]!.event.val := by
  obtain ⟨hr,he⟩ := chain_read_retained original last batches hc reads hm k hk
  have hlen := chain_length original last batches hc
  exact bounded_read_requirement scratch required first last widths ht _ _ (by omega) begin hf hb he

theorem forward_read_live_after_batches (initial forward last : LastUses) (rows : Rows)
    (inputs : Nat) (output : Usize) (hf : forwardPost initial rows inputs output (true,forward))
    (batches : List Reads) (hc : RetentionChain forward batches last)
    (scratch required : Requirements) (first : First) (widths : Words)
    (ht : tablePost scratch first last widths (true,required))
    (j k : Nat) (hj : j < initial.length) (hk : inputs ≤ k) (hkl : k < rows.length)
    (hread : readsRegister rows.val[k]! j) (begin : Usize) (hfirst : first.val[j]! = some begin)
    (hbirth : begin.val ≤ k) : liveRequirement required j k := by
  have hlen : forward.length = initial.length := hf.1
  have hlen' := chain_length forward last batches hc
  have hv := forward_operand_retained initial forward rows inputs output hf j k hj hk hkl hread
  have hv' := chain_no_shorten forward last batches hc j (by omega)
  exact bounded_read_requirement scratch required first last widths ht j k (by omega) begin hfirst hbirth (by omega)

theorem output_live_after_batches (initial forward last : LastUses) (rows : Rows)
    (inputs : Nat) (output : Usize) (hf : forwardPost initial rows inputs output (true,forward))
    (batches : List Reads) (hc : RetentionChain forward batches last)
    (scratch required : Requirements) (first : First) (widths : Words)
    (ht : tablePost scratch first last widths (true,required)) (begin : Usize)
    (hfirst : first.val[output.val]! = some begin) (hbirth : begin.val ≤ rows.length) :
    liveRequirement required output.val rows.length := by
  have ho := (hf.2.1.mp rfl).2.2.1
  have hlen : forward.length = initial.length := hf.1
  have hlen' := chain_length forward last batches hc
  have hv := forward_output_retained initial forward rows inputs output hf
  have hv' := chain_no_shorten forward last batches hc output.val (by omega)
  exact bounded_read_requirement scratch required first last widths ht _ _ (by omega) begin hfirst hbirth (by omega)

end AxiomADResearch.NativeV4ScheduleBridge
