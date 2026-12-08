import NativeV4AdjointEnds
import NativeV4ScheduleBridge

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeV4ReverseBridge
open native_guards
open AxiomADResearch.NativeV4GraphActivity (Flags Rows)
open AxiomADResearch.NativeV4ReverseArrivals
open AxiomADResearch.NativeV4AdjointEnds
open AxiomADResearch.NativeV4ExportEvents (LastUses)
open AxiomADResearch.NativeV4BuildRequirements (Words tablePost)
open AxiomADResearch.NativeV4Requirements (Requirements Entries Inverse)
open AxiomADResearch.NativeV4SpanLoop (Cells)
open AxiomADResearch.NativeV4SlotBinding (Slots)
open AxiomADResearch.NativeV4ScheduleBridge

local instance : Inhabited ActivityRow := ⟨⟨none,none⟩⟩

/-- Both logical cotangents are live at the event of a reached reverse
    dependency. No extra assumed lifetime inequality is needed. -/
theorem reverse_pair_live (original current : Arrivals) (active : Flags) (rows : Rows)
    (initial last : LastUses) (inputs j k : Nat)
    (hg : graphPost original active rows inputs (true,current))
    (he : endpointsPost initial current inputs (true,last))
    (scratch required : Requirements) (widths : Words)
    (ht : tablePost scratch current last widths (true,required))
    (hk : inputs ≤ k) (hkn : k < rows.length) (hr : reached current k)
    (hedge : edge active rows.val[k]! j)
    (hseed : ∀ e, value original.val[k]! = some e → e ≤ rows.length) :
    j ≠ k ∧ liveRequirement required j (2*rows.length-k) ∧ liveRequirement required k (2*rows.length-k) := by
  have hlen : rows.length = original.length := (hg.2.1.mp rfl).1
  have hcur : current.length = original.length := hg.1
  have hlast : last.length = current.length := (he.2.2 rfl).1
  have hjk := edge_prior active rows.val[k]! k j ((hg.2.2 rfl).2.1 k hk hkn) hedge
  obtain ⟨a,ha,hab,hae⟩ := reverse_destination_live original current active rows initial last inputs j k hg he hk hkn hr hedge
  obtain ⟨b,hb,hbb,hbe⟩ := reverse_source_live original current active rows initial last inputs k hg he hk hkn hr hseed
  refine ⟨by omega,?_,?_⟩
  · exact bounded_read_requirement scratch required current last widths ht j _ (by omega) a ha hab (by omega)
  · exact bounded_read_requirement scratch required current last widths ht k _ (by omega) b hb (by omega) (by omega)

/-- For admitted allocation certificates the actual returned source and
    destination adjoint spans are disjoint at every active reverse edge. -/
theorem reverse_pair_slots_disjoint (original current : Arrivals) (active : Flags) (rows : Rows)
    (initial last : LastUses) (inputs j k : Nat)
    (hg : graphPost original active rows inputs (true,current))
    (he : endpointsPost initial current inputs (true,last))
    (scratch required : Requirements) (widths : Words)
    (ht : tablePost scratch current last widths (true,required))
    (hk : inputs ≤ k) (hkn : k < rows.length) (hr : reached current k)
    (hedge : edge active rows.val[k]! j)
    (hseed : ∀ e, value original.val[k]! = some e → e ≤ rows.length)
    (xs : Entries) (inverse : Inverse) (cells : Cells) (slots : Slots) :
    admit_required_layout required xs inverse cells slots ⦃ r => r.1 = some .Valid →
      ∀ s u : Span, r.2.2.val[j]! = some s → r.2.2.val[k]! = some u →
        s.start.val + s.len.val ≤ u.start.val ∨ u.start.val + u.len.val ≤ s.start.val ⦄ := by
  obtain ⟨hne,hj,hk'⟩ := reverse_pair_live original current active rows initial last inputs j k hg he scratch required widths ht hk hkn hr hedge hseed
  exact admitted_simultaneous_reads_disjoint required xs inverse cells slots j k _ hne hj hk'

end AxiomADResearch.NativeV4ReverseBridge
