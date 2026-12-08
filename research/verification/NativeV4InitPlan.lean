import NativeV4Initialization
import NativeV4RequiredAdmission

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4InitPlan
open native_guards AxiomADResearch.NativeV4Initialization AxiomADResearch.NativeV4ArenaLoop
open AxiomADResearch.NativeV4Requirements (Requirements Inverse exactRequirements fieldsMatch)
open AxiomADResearch.NativeV4RequiredAdmission (required_unique actual_entry_required)
open AxiomADResearch.NativeV4SpanLoop (Cells)
open AxiomADResearch.NativeV4SlotBinding (physicalSpan)

local instance : Inhabited LayoutEntry := ⟨⟨0#usize,0#usize,0#usize,0#usize,0#usize⟩⟩
local instance : Inhabited InitEvent := ⟨⟨0#usize,⟨0#usize,0#usize⟩⟩⟩

def projectedEvent (a : LayoutEntry) (q : InitEvent) : Prop :=
  q.event = a.first ∧ q.span = physicalSpan a

theorem init_event_from_entry_spec (a : LayoutEntry) :
    init_event_from_entry a ⦃ r => projectedEvent a r ⦄ := by
  simp [init_event_from_entry,projectedEvent,physicalSpan]

def initPrefix (out : InitEvents) (entries : Entries) (i : Nat) : Prop :=
  out.length = entries.length ∧ ∀ j < i, projectedEvent entries.val[j]! out.val[j]!

def initPlanPost (out : InitEvents) (entries : Entries) (r : Bool × InitEvents) : Prop :=
  r.2.length = out.length ∧ (r.1 = true ↔ out.length = entries.length) ∧
  (r.1 = true → initPrefix r.2 entries entries.length) ∧ (r.1 = false → r.2 = out)

theorem init_prefix_empty (out : InitEvents) (entries : Entries) (h : out.length = entries.length) :
    initPrefix out entries 0 := by
  refine ⟨h,?_⟩
  intro j hj; omega

theorem init_prefix_extend (out : InitEvents) (entries : Entries) (i : Nat) (v : InitEvent)
    (hi : i < entries.length) (hp : initPrefix out entries i) (hv : projectedEvent entries.val[i]! v) :
    initPrefix (out.setAtNat i v) entries (i+1) := by
  refine ⟨by rw [Slice.setAtNat_length,hp.1],?_⟩
  intro j hj
  rw [Slice.getElem!_Nat_setAtNat _ _ _ _ (by have := hp.1; omega)]
  by_cases h : j=i
  · subst j; simpa using hv
  · rw [ite_eq_right h]
    exact hp.2 j (by omega)

private theorem init_plan_loop_spec (out : InitEvents) (entries : Entries) (i : Usize)
    (hi : i.val ≤ entries.length) (hp : initPrefix out entries i.val) :
    build_init_events_loop out entries i ⦃ r => initPrefix r entries entries.length ⦄ := by
  unfold build_init_events_loop
  apply loop.spec_decr_nat (fun p : InitEvents × Usize => entries.length-p.2.val)
    (fun p => p.2.val ≤ entries.length ∧ initPrefix p.1 entries p.2.val) _ _ _ ?_ ⟨hi,hp⟩
  rintro ⟨out,i⟩ ⟨hi,hp⟩
  dsimp only at hi hp ⊢
  unfold build_init_events_loop.body
  dsimp only
  split
  next h =>
    have hb : i.val < entries.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec entries i hb)
    intro entry he
    have he' : entry = entries.val[i.val]! := by rw [he,getElem!_pos entries.val i.val hb]
    clear he; subst entry
    apply WP.spec_bind (init_event_from_entry_spec entries.val[i.val]!)
    intro v hv
    apply WP.spec_bind (Slice.update_spec out i v (by have := hp.1; omega))
    intro next hn; subst next
    have hm : i.val + (1#usize).val ≤ Usize.max := by have := entries.property; scalar_tac
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
    intro k hk
    have hk' : k.val = i.val+1 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨⟨by omega,by simpa only [hk',Slice.set] using init_prefix_extend out entries i.val v hb hp hv⟩,by omega⟩
  next h =>
    have hn : ¬ i.val < entries.length := by simpa using h
    have he : i.val = entries.length := by omega
    exact (WP.spec_ok _).mpr (by simpa only [he] using hp)

theorem build_init_events_spec (out : InitEvents) (entries : Entries) :
    build_init_events out entries ⦃ r => initPlanPost out entries r ⦄ := by
  unfold build_init_events
  dsimp only
  split
  next h =>
    have hn : out.length ≠ entries.length := by simpa using h
    apply (WP.spec_ok _).mpr
    refine ⟨rfl,⟨?_,?_⟩,?_,?_⟩
    · intro hf; cases hf
    · intro he; exact False.elim (hn he)
    · intro hf; cases hf
    · intro _; rfl
  next h =>
    have he : out.length = entries.length := by simpa using h
    apply WP.spec_bind (init_plan_loop_spec out entries 0#usize (by simp) (by simpa using init_prefix_empty out entries he))
    intro r hr
    exact (WP.spec_ok _).mpr ⟨hr.1.trans he.symm,⟨fun _ => he,fun _ => rfl⟩,fun _ => hr,by intro h; cases h⟩

/-- The actual allocation order is already chronological, so there is no
    separate trusted initializer sort. -/
theorem admitted_init_sorted (initial : Cells) (entries : Entries) (init : InitEvents)
    (ha : admitted initial entries entries.length) (hp : initPrefix init entries entries.length) :
    sortedEvents init := by
  intro j k hj hk
  have hk' : k < entries.length := by have := hp.1; omega
  have hj' : j < entries.length := by omega
  rw [(hp.2 j hj').1,(hp.2 k hk').1]
  by_cases he : j=k
  · simp [he]
  · exact (ha k hk').2.2.2.1 j (by omega)

theorem admitted_init_valid (initial : Cells) (entries : Entries) (init : InitEvents)
    (ha : admitted initial entries entries.length) (hp : initPrefix init entries entries.length) (i : Nat)
    (hi : i < init.length) : validSpan initial.length init.val[i]!.span := by
  have he : i < entries.length := by have := hp.1; omega
  rw [(hp.2 i he).2]
  exact ⟨(ha i he).1,(ha i he).2.1⟩

/-- Every required register has exactly one initialization entry associated
    with its certificate row, and that entry carries the actual first event. -/
theorem required_init_event (required : Requirements) (entries : Entries) (inverse : Inverse)
    (init : InitEvents) (h : exactRequirements required entries inverse)
    (hp : initPrefix init entries entries.length) (reg : Nat) (hr : reg < required.length)
    (q : LifetimeRequirement) (hq : required.val[reg]! = some q) :
    ∃ i < init.length, entries.val[i]!.register.val = reg ∧ init.val[i]!.event = q.first ∧
      init.val[i]!.span = physicalSpan entries.val[i]! ∧
      ∀ j < init.length, entries.val[j]!.register.val = reg → j=i := by
  obtain ⟨i,hi,hm,hu⟩ := required_unique required entries inverse h reg hr q hq
  refine ⟨i,by have := hp.1; omega,hm.1, (hp.2 i hi).1.trans hm.2.1,(hp.2 i hi).2,?_⟩
  intro j hj he
  exact hu j (by have := hp.1; omega) he

theorem init_no_extra (required : Requirements) (entries : Entries) (inverse : Inverse)
    (init : InitEvents) (h : exactRequirements required entries inverse)
    (hp : initPrefix init entries entries.length) (i : Nat) (hi : i < init.length) :
    entries.val[i]!.register.val < required.length ∧ ∃ q : LifetimeRequirement,
      required.val[entries.val[i]!.register.val]! = some q ∧ init.val[i]!.event = q.first ∧ init.val[i]!.span.len = q.len := by
  have he : i < entries.length := by have := hp.1; omega
  obtain ⟨hr,q,hq,hm⟩ := actual_entry_required required entries inverse h i he
  refine ⟨hr,q,hq,(hp.2 i he).1.trans hm.2.1,?_⟩
  rw [(hp.2 i he).2]
  exact hm.2.2.2

/-- Unit seeding is exactly a single scalar write, with no writes for an
    absent output or invalid scalar span. The unit value is supplied by the
    numerical caller; no floating-point arithmetic is assumed here. -/
def seedPost {T : Type _} [Inhabited T] (a : Slice T) (output : Option Span) (one : T) (r : Bool × Slice T) : Prop :=
  match output with
  | none => r = (true,a)
  | some s => r.2.length = a.length ∧ (r.1 = true ↔ s.len.val = 1 ∧ s.start.val < a.length) ∧
    (r.1 = true → ∀ j < a.length, r.2.val[j]! = if j=s.start.val then one else a.val[j]!) ∧
    (r.1 = false → r.2 = a)

theorem seed_adjoint_spec {T : Type _} [Inhabited T] (copy : core.marker.Copy T)
    (a : Slice T) (output : Option Span) (one : T) :
    seed_adjoint copy a output one ⦃ r => seedPost a output one r ⦄ := by
  cases output with
  | none => simp [seed_adjoint,seedPost]
  | some s =>
    unfold seed_adjoint
    dsimp only
    split
    next h =>
      have hs : s.len.val = 1 := by simp [h]
      apply WP.spec_mono (fill_span_spec copy a s one)
      intro r hr
      refine ⟨hr.1,?_,?_,hr.2.2.2⟩
      · rw [hr.2.1]
        unfold validSpan
        omega
      · intro ht j hj
        have hv := hr.2.2.1 ht j hj
        have hh : containsCell s j ↔ j=s.start.val := by unfold containsCell; omega
        by_cases he : j=s.start.val
        · rw [ite_eq_left (hh.mpr he)] at hv
          rw [ite_eq_left he]; exact hv
        · rw [ite_eq_right (fun h => he (hh.mp h))] at hv
          rw [ite_eq_right he]; exact hv
    next h =>
      have hs : s.len.val ≠ 1 := by intro he; apply h; scalar_tac
      simp [seedPost,hs]

end AxiomADResearch.NativeV4InitPlan
