import NativeV4SlotBinding
import NativeV4Requirements

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeV4RequiredAdmission
open native_guards AxiomADResearch.NativeV4Requirements AxiomADResearch.NativeV4SlotBinding
open AxiomADResearch.NativeV4SpanLoop

local instance : Inhabited LayoutEntry := ⟨⟨0#usize,0#usize,0#usize,0#usize,0#usize⟩⟩

private theorem word_eq (x y : Usize) : x = y ↔ x.val = y.val := by
  constructor <;> intro h <;> scalar_tac

theorem required_present (required : Requirements) (xs : Entries) (inverse : Inverse)
    (h : exactRequirements required xs inverse) (r : Nat) (hr : r < required.length)
    (q : LifetimeRequirement) (hq : required.val[r]! = some q) :
    ∃ k : Usize, inverse.val[r]! = some k ∧ k.val < xs.length ∧ fieldsMatch r q xs.val[k.val]! := by
  have hm := h.1.2 r hr
  rw [hq] at hm
  cases hi : inverse.val[r]! with
  | none => simp [hi,requiredRow] at hm
  | some k =>
    rw [hi] at hm
    exact ⟨k,rfl,hm⟩

theorem actual_entry_required (required : Requirements) (xs : Entries) (inverse : Inverse)
    (h : exactRequirements required xs inverse) (i : Nat) (hi : i < xs.length) :
    let a := xs.val[i]!
    a.register.val < required.length ∧ ∃ q, required.val[a.register.val]! = some q ∧ fieldsMatch a.register.val q a := by
  obtain ⟨hb,k,hk,he⟩ := h.2 i hi
  have hr : xs.val[i]!.register.val < required.length := by have := h.1.1; omega
  have hm := h.1.2 _ hr
  rw [hk] at hm
  cases hq : required.val[xs.val[i]!.register.val]! with
  | none =>
    rw [hq] at hm
    exact False.elim hm
  | some q =>
    rw [hq] at hm
    exact ⟨hr,q,hq,by simpa only [he] using (show fieldsMatch _ q xs.val[k.val]! from hm.2)⟩

theorem unique_entry_register (required : Requirements) (xs : Entries) (inverse : Inverse)
    (h : exactRequirements required xs inverse) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length)
    (he : xs.val[i]!.register.val = xs.val[j]!.register.val) : i = j := by
  obtain ⟨_,k,hk,hki⟩ := h.2 i hi
  obtain ⟨_,l,hl,hlj⟩ := h.2 j hj
  rw [he,hl] at hk
  have hkl := Option.some.inj hk
  exact hki.symm.trans ((congrArg (fun x : Usize => x.val) hkl.symm).trans hlj)

theorem required_unique (required : Requirements) (xs : Entries) (inverse : Inverse)
    (h : exactRequirements required xs inverse) (r : Nat) (hr : r < required.length)
    (q : LifetimeRequirement) (hq : required.val[r]! = some q) :
    ∃ i : Nat, i < xs.length ∧ fieldsMatch r q xs.val[i]! ∧
      ∀ j < xs.length, xs.val[j]!.register.val = r → j = i := by
  obtain ⟨k,_,hk,hm⟩ := required_present required xs inverse h r hr q hq
  exact ⟨k.val,hk,hm,fun j hj he => unique_entry_register required xs inverse h j k.val hj hk (he.trans hm.1.symm)⟩

theorem absent_register (required : Requirements) (xs : Entries) (inverse : Inverse)
    (h : exactRequirements required xs inverse) (r : Nat) (hn : required.val[r]! = none)
    (i : Nat) (hi : i < xs.length) : xs.val[i]!.register.val ≠ r := by
  intro he
  obtain ⟨_,q,hq,_⟩ := actual_entry_required required xs inverse h i hi
  rw [he,hn] at hq
  cases hq

def requiredAdmission (required : Requirements) (xs : Entries) (inverse : Inverse) (slots : Slots) : Prop :=
  slots.length = required.length ∧ exactRequirements required xs inverse

def requiredPost (required : Requirements) (xs : Entries) (inverse : Inverse) (cells : Cells) (slots : Slots)
    (r : Option ArenaValidation × Cells × Slots) : Prop :=
  match r.1 with
  | none => ¬ requiredAdmission required xs inverse slots ∧ r.2.1 = cells ∧ r.2.2 = slots
  | some status => requiredAdmission required xs inverse slots ∧ combinedPost cells slots xs (status,r.2.1,r.2.2)

theorem admit_required_layout_spec (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) :
    admit_required_layout required xs inverse cells slots ⦃ r => requiredPost required xs inverse cells slots r ⦄ := by
  unfold admit_required_layout
  dsimp only
  split
  next h =>
    have hne : slots.length ≠ required.length := by simpa [word_eq] using h
    simp [requiredPost,requiredAdmission,hne]
  next h =>
    have he : slots.length = required.length := by simpa [word_eq] using h
    apply WP.spec_bind (check_layout_requirements_spec required xs inverse)
    intro b hb
    split
    next ht =>
      have hr := hb.mp ht
      apply WP.spec_bind (admit_layout_spec cells slots xs)
      rintro ⟨status,newCells,newSlots⟩ hp
      apply (WP.spec_ok _).mpr
      exact ⟨⟨he,hr⟩,hp⟩
    next hf =>
      have hn : ¬ exactRequirements required xs inverse := fun h => hf (hb.mpr h)
      simp [requiredPost,requiredAdmission,hn]

private theorem valid_post (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) (r : Option ArenaValidation × Cells × Slots)
    (h : requiredPost required xs inverse cells slots r) (hv : r.1 = some .Valid) :
    requiredAdmission required xs inverse slots ∧ combinedPost cells slots xs (.Valid,r.2.1,r.2.2) := by
  rcases r with ⟨status,newCells,newSlots⟩
  dsimp only at hv
  subst status
  exact h

/-- The actual native admission is exact in both directions, including
    physical failure after an exact logical correspondence. -/
theorem admitted_required_iff (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) :
    admit_required_layout required xs inverse cells slots ⦃ r =>
      r.1 = some .Valid ↔ requiredAdmission required xs inverse slots ∧
        AxiomADResearch.NativeV4ArenaLoop.admitted cells xs xs.length ∧ registersValid slots xs xs.length ⦄ := by
  apply WP.spec_mono (admit_required_layout_spec required xs inverse cells slots)
  rintro ⟨status,c,s⟩ h
  cases status with
  | none =>
    change ¬ requiredAdmission required xs inverse slots ∧ c = cells ∧ s = slots at h
    simp [h.1]
  | some a =>
    change requiredAdmission required xs inverse slots ∧ combinedPost cells slots xs (a,c,s) at h
    simp [h.1,h.2.2.2.1]

/-- Every required register has an actual returned slot of exactly its
    required width. The physical span is nonempty and in bounds. -/
theorem admitted_required_slot (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) :
    admit_required_layout required xs inverse cells slots ⦃ r => r.1 = some .Valid →
      ∀ reg < required.length, ∀ q : LifetimeRequirement, required.val[reg]! = some q →
        ∃ s : Span, reg < r.2.2.length ∧ r.2.2.val[reg]! = some s ∧
          s.len = q.len ∧ 0 < s.len.val ∧ s.start.val + s.len.val ≤ r.2.1.length ⦄ := by
  apply WP.spec_mono (admit_required_layout_spec required xs inverse cells slots)
  intro r h hv reg hreg q hq
  obtain ⟨hr,hp⟩ := valid_post required xs inverse cells slots r h hv
  obtain ⟨k,_,hk,hm⟩ := required_present required xs inverse hr.2 reg hreg q hq
  have ha := (hp.2.2.1.mp rfl).1
  have htable := (hp.2.2.2 rfl).2
  obtain ⟨hpos,hcap,_⟩ := ha k.val hk
  have hbound : reg < slots.length := by rw [hr.1]; exact hreg
  have hs := (htable reg hbound).1 k.val hk hm.1
  refine ⟨physicalSpan xs.val[k.val]!,by rw [hp.2.1]; exact hbound,hs,hm.2.2.2,hpos,?_⟩
  rw [hp.1]
  exact hcap

/-- An absent requirement cannot acquire a new slot (and is therefore absent
    in the actual table when its initial scratch slot was empty). -/
theorem admitted_absent_slot (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) :
    admit_required_layout required xs inverse cells slots ⦃ r => r.1 = some .Valid →
      ∀ reg < required.length, required.val[reg]! = none → r.2.2.val[reg]! = slots.val[reg]! ⦄ := by
  apply WP.spec_mono (admit_required_layout_spec required xs inverse cells slots)
  intro r h hv reg hreg hn
  obtain ⟨hr,hp⟩ := valid_post required xs inverse cells slots r h hv
  have hbound : reg < slots.length := by rw [hr.1]; exact hreg
  exact ((hp.2.2.2 rfl).2 reg hbound).2 (fun i hi => absent_register required xs inverse hr.2 reg hn i hi)

/-- Nonaliasing expressed using logical register requirements and the actual
    returned executor slots, rather than lifetimes asserted by the allocator. -/
theorem admitted_required_slots_disjoint (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) :
    admit_required_layout required xs inverse cells slots ⦃ r => r.1 = some .Valid →
      ∀ i j event : Nat, i < required.length → j < required.length → i ≠ j →
      ∀ q t : LifetimeRequirement, required.val[i]! = some q → required.val[j]! = some t →
      q.first.val ≤ event → event ≤ q.last.val → t.first.val ≤ event → event ≤ t.last.val →
      ∀ s u : Span, r.2.2.val[i]! = some s → r.2.2.val[j]! = some u →
      s.start.val + s.len.val ≤ u.start.val ∨ u.start.val + u.len.val ≤ s.start.val ⦄ := by
  apply WP.spec_mono (admit_required_layout_spec required xs inverse cells slots)
  intro r h hv i j event hi hj hne q t hq ht hqf hql htf htl s u hs hu
  obtain ⟨hr,hp⟩ := valid_post required xs inverse cells slots r h hv
  obtain ⟨k,_,hk,hm⟩ := required_present required xs inverse hr.2 i hi q hq
  obtain ⟨l,_,hl,hn⟩ := required_present required xs inverse hr.2 j hj t ht
  have htable := (hp.2.2.2 rfl).2
  have hib : i < slots.length := by rw [hr.1]; exact hi
  have hjb : j < slots.length := by rw [hr.1]; exact hj
  have hsi := (htable i hib).1 k.val hk hm.1
  have huj := (htable j hjb).1 l.val hl hn.1
  rw [hs] at hsi
  rw [hu] at huj
  have hse := Option.some.inj hsi
  have hue := Option.some.inj huj
  subst s
  subst u
  have ha := (hp.2.2.1.mp rfl).1
  have hkLive : xs.val[k.val]!.first.val ≤ event ∧ event ≤ xs.val[k.val]!.last.val := by rw [hm.2.1,hm.2.2.1]; exact ⟨hqf,hql⟩
  have hlLive : xs.val[l.val]!.first.val ≤ event ∧ event ≤ xs.val[l.val]!.last.val := by rw [hn.2.1,hn.2.2.1]; exact ⟨htf,htl⟩
  have hkl : k.val ≠ l.val := by
    intro he
    apply hne
    rw [he] at hm
    exact hm.1.symm.trans hn.1
  rcases Nat.lt_or_gt_of_ne hkl with hlt | hgt
  · exact admitted_live_disjoint cells xs ha k.val l.val event hlt hl hkLive hlLive
  · exact (admitted_live_disjoint cells xs ha l.val k.val event hgt hk hlLive hkLive).symm

/-- Wrong slot-table cardinality is rejected without touching either buffer. -/
theorem reject_slot_length (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) (hn : slots.length ≠ required.length) :
    admit_required_layout required xs inverse cells slots ⦃ r =>
      r.1 = none ∧ r.2.1 = cells ∧ r.2.2 = slots ⦄ := by
  apply WP.spec_mono (admit_required_layout_spec required xs inverse cells slots)
  rintro ⟨status,c,s⟩ h
  cases status with
  | none => exact ⟨rfl,h.2⟩
  | some a => exact False.elim (hn h.1.1)

/-- A missing required register cannot be masked by a forged inverse. -/
theorem reject_missing_requirement (required : Requirements) (xs : Entries) (inverse : Inverse)
    (cells : Cells) (slots : Slots) (reg : Nat) (hr : reg < required.length)
    (q : LifetimeRequirement) (hq : required.val[reg]! = some q)
    (hn : ∀ i < xs.length, xs.val[i]!.register.val ≠ reg) :
    admit_required_layout required xs inverse cells slots ⦃ r =>
      r.1 = none ∧ r.2.1 = cells ∧ r.2.2 = slots ⦄ := by
  apply WP.spec_mono (admit_required_layout_spec required xs inverse cells slots)
  rintro ⟨status,c,s⟩ h
  cases status with
  | none => exact ⟨rfl,h.2⟩
  | some a =>
    obtain ⟨k,_,hk,hm⟩ := required_present required xs inverse h.1.2 reg hr q hq
    exact False.elim (hn k.val hk hm.1)

end AxiomADResearch.NativeV4RequiredAdmission
