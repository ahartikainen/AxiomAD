import NativeGuards

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4Requirements
open native_guards

local instance : Inhabited LayoutEntry := ⟨⟨0#usize,0#usize,0#usize,0#usize,0#usize⟩⟩

abbrev Requirements := Slice (Option LifetimeRequirement)
abbrev Entries := Slice LayoutEntry
abbrev Inverse := Slice (Option Usize)

/-- Exact logical fields; the physical offset is deliberately unconstrained. -/
def fieldsMatch (r : Nat) (q : LifetimeRequirement) (a : LayoutEntry) : Prop :=
  a.register.val = r ∧ a.first = q.first ∧ a.last = q.last ∧ a.len = q.len

def requiredRow (r : Nat) (q : Option LifetimeRequirement) (k : Option Usize) (xs : Entries) : Prop :=
  match q, k with
  | none, none => True
  | some l, some i => i.val < xs.length ∧ fieldsMatch r l xs.val[i.val]!
  | _, _ => False

def inverseRow (i : Nat) (a : LayoutEntry) (inverse : Inverse) : Prop :=
  a.register.val < inverse.length ∧ ∃ k : Usize,
    inverse.val[a.register.val]! = some k ∧ k.val = i

/-- Both directions of the correspondence are necessary: the first excludes
    missing and altered requirements; the second excludes extras and duplicates. -/
def allRequired (required : Requirements) (xs : Entries) (inverse : Inverse) : Prop :=
  required.length = inverse.length ∧ ∀ r < required.length,
    requiredRow r required.val[r]! inverse.val[r]! xs

def allInverse (xs : Entries) (inverse : Inverse) : Prop :=
  ∀ i < xs.length, inverseRow i xs.val[i]! inverse

def exactRequirements (required : Requirements) (xs : Entries) (inverse : Inverse) : Prop :=
  allRequired required xs inverse ∧ allInverse xs inverse

private theorem word_eq (x y : Usize) : x = y ↔ x.val = y.val := by
  constructor <;> intro h <;> scalar_tac

theorem requirement_matches_spec (r : Usize) (q : Option LifetimeRequirement) (k : Option Usize) (xs : Entries) :
    requirement_matches r q k xs ⦃ b => b = true ↔ requiredRow r.val q k xs ⦄ := by
  cases q with
  | none => cases k <;> simp [requirement_matches,requiredRow]
  | some l =>
    cases k with
    | none => simp [requirement_matches,requiredRow]
    | some i =>
      simp only [requirement_matches,requiredRow]
      split
      next h =>
        have hb : xs.length ≤ i.val := by simpa using h
        simp [Nat.not_lt.mpr hb]
      next h =>
        have hb : i.val < xs.length := by simpa using h
        apply WP.spec_bind (Slice.index_usize_spec xs i hb)
        intro a ha
        have he : a = xs.val[i.val]! := by rw [ha, getElem!_pos xs.val i.val hb]
        rw [← he]
        by_cases hr : a.register = r
        · by_cases hf : a.first = l.first
          · by_cases hl : a.last = l.last <;> simp [hr,hf,hl,hb,fieldsMatch,word_eq]
          · simp [hr,hf,hb,fieldsMatch,word_eq]
        · have hrv : a.register.val ≠ r.val := mt (word_eq _ _).mpr hr
          simp [hr,hb,fieldsMatch,hrv,word_eq]

theorem inverse_matches_spec (i : Usize) (a : LayoutEntry) (inverse : Inverse) :
    inverse_matches i a inverse ⦃ b => b = true ↔ inverseRow i.val a inverse ⦄ := by
  unfold inverse_matches inverseRow
  dsimp only
  split
  next h =>
    have hb : inverse.length ≤ a.register.val := by simpa using h
    simp [Nat.not_lt.mpr hb]
  next h =>
    have hb : a.register.val < inverse.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec inverse a.register hb)
    intro o ho
    have he : o = inverse.val[a.register.val]! := by rw [ho, getElem!_pos inverse.val a.register.val hb]
    clear ho
    subst o
    cases hh : inverse.val[a.register.val]! with
    | none => simp [hb]
    | some k =>
      simp only [WP.spec_ok, hb, true_and, decide_eq_true_eq, Option.some.injEq, word_eq]
      exact ⟨fun h => ⟨k,rfl,h⟩,fun ⟨j,h1,h2⟩ => h1.trans h2⟩

private theorem required_loop_spec (required : Requirements) (xs : Entries) (inverse : Inverse)
    (i : Usize) (hlen : required.length = inverse.length) (hi : i.val ≤ required.length)
    (hp : ∀ j < i.val, requiredRow j required.val[j]! inverse.val[j]! xs) :
    check_required_rows_loop required xs inverse i ⦃ b => b = true ↔ allRequired required xs inverse ⦄ := by
  unfold check_required_rows_loop
  apply loop.spec_decr_nat (fun j : Usize => required.length - j.val)
    (fun j => j.val ≤ required.length ∧ ∀ k < j.val, requiredRow k required.val[k]! inverse.val[k]! xs)
    _ _ _ ?_ ⟨hi,hp⟩
  intro j hj
  obtain ⟨hj,hp⟩ := hj
  unfold check_required_rows_loop.body
  dsimp only
  split
  next h =>
    have hlt : j.val < required.length := by simpa using h
    have hil : j.val < inverse.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec required j hlt)
    intro q hq
    have hq' : q = required.val[j.val]! := by rw [hq, getElem!_pos required.val j.val hlt]
    clear hq
    subst q
    apply WP.spec_bind (Slice.index_usize_spec inverse j hil)
    intro k hk
    have hk' : k = inverse.val[j.val]! := by rw [hk, getElem!_pos inverse.val j.val hil]
    clear hk
    subst k
    apply WP.spec_bind (requirement_matches_spec j required.val[j.val]! inverse.val[j.val]! xs)
    intro b hb
    split
    next htrue =>
      have hr := hb.mp htrue
      have hm : j.val + (1#usize).val ≤ Usize.max := by have := required.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) hm)
      intro next hn
      have hnext : next.val = j.val + 1 := by simpa using hn
      simp only [WP.spec_ok]
      refine ⟨⟨by omega,?_⟩,by omega⟩
      intro t ht
      by_cases he : t = j.val
      · simpa [he] using hr
      · exact hp t (by omega)
    next hfalse =>
      simp only [WP.spec_ok]
      constructor
      · intro h; cases h
      · intro hall
        exact False.elim (hfalse (hb.mpr (hall.2 j.val hlt)))
  next h =>
    have hn : ¬ j.val < required.length := by simpa using h
    have he : j.val = required.length := by omega
    simp only [WP.spec_ok, true_iff]
    exact ⟨hlen, fun k hk => hp k (by omega)⟩

theorem check_required_rows_spec (required : Requirements) (xs : Entries) (inverse : Inverse) :
    check_required_rows required xs inverse ⦃ b => b = true ↔ allRequired required xs inverse ⦄ := by
  unfold check_required_rows
  dsimp only
  split
  next h =>
    have hne : required.length ≠ inverse.length := by simpa [word_eq] using h
    simp [allRequired,hne]
  next h =>
    have he : required.length = inverse.length := by simpa [word_eq] using h
    apply required_loop_spec required xs inverse _ he
    · simp
    · intro k hk; simp at hk

private theorem inverse_loop_spec (xs : Entries) (inverse : Inverse) (i : Usize)
    (hi : i.val ≤ xs.length) (hp : ∀ j < i.val, inverseRow j xs.val[j]! inverse) :
    check_inverse_rows_loop xs inverse i ⦃ b => b = true ↔ allInverse xs inverse ⦄ := by
  unfold check_inverse_rows_loop
  apply loop.spec_decr_nat (fun j : Usize => xs.length - j.val)
    (fun j => j.val ≤ xs.length ∧ ∀ k < j.val, inverseRow k xs.val[k]! inverse)
    _ _ _ ?_ ⟨hi,hp⟩
  intro j hj
  obtain ⟨hj,hp⟩ := hj
  unfold check_inverse_rows_loop.body
  dsimp only
  split
  next h =>
    have hlt : j.val < xs.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec xs j hlt)
    intro a ha
    have ha' : a = xs.val[j.val]! := by rw [ha, getElem!_pos xs.val j.val hlt]
    clear ha
    subst a
    apply WP.spec_bind (inverse_matches_spec j xs.val[j.val]! inverse)
    intro b hb
    split
    next htrue =>
      have hr := hb.mp htrue
      have hm : j.val + (1#usize).val ≤ Usize.max := by have := xs.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) hm)
      intro next hn
      have hnext : next.val = j.val + 1 := by simpa using hn
      simp only [WP.spec_ok]
      refine ⟨⟨by omega,?_⟩,by omega⟩
      intro t ht
      by_cases he : t = j.val
      · simpa [he] using hr
      · exact hp t (by omega)
    next hfalse =>
      simp only [WP.spec_ok]
      constructor
      · intro h; cases h
      · intro hall
        exact False.elim (hfalse (hb.mpr (hall j.val hlt)))
  next h =>
    have hn : ¬ j.val < xs.length := by simpa using h
    have he : j.val = xs.length := by omega
    simp only [WP.spec_ok, true_iff]
    exact fun k hk => hp k (by omega)

theorem check_inverse_rows_spec (xs : Entries) (inverse : Inverse) :
    check_inverse_rows xs inverse ⦃ b => b = true ↔ allInverse xs inverse ⦄ := by
  unfold check_inverse_rows
  apply inverse_loop_spec
  · simp
  · intro j hj; simp at hj

theorem check_layout_requirements_spec (required : Requirements) (xs : Entries) (inverse : Inverse) :
    check_layout_requirements required xs inverse ⦃ b => b = true ↔ exactRequirements required xs inverse ⦄ := by
  unfold check_layout_requirements
  apply WP.spec_bind (check_required_rows_spec required xs inverse)
  intro b hb
  cases b
  · simp only [Bool.false_eq_true, false_iff] at hb
    simp [exactRequirements,hb]
  · apply WP.spec_mono (check_inverse_rows_spec xs inverse)
    intro b h
    simp [exactRequirements, hb.mp rfl, h]

end AxiomADResearch.NativeV4Requirements
