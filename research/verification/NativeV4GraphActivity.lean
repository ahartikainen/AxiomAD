import NativeV4ActivityEvents

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4GraphActivity
open native_guards AxiomADResearch.NativeV4ActivityEvents AxiomADResearch.NativeV4Admission

abbrev Flags := Slice Bool
abbrev Rows := Slice ActivityRow
local instance : Inhabited ActivityRow := ⟨⟨none,none⟩⟩

def before (r : Nat) (a : Option Usize) : Prop :=
  match a with
  | none => True
  | some i => i.val < r

def rowBefore (r : Nat) (row : ActivityRow) : Prop := before r row.a ∧ before r row.b

def bit (flags : Flags) (a : Option Usize) : Bool :=
  match a with
  | none => false
  | some i => flags.val[i.val]!

def rowBit (flags : Flags) (row : ActivityRow) : Bool := bit flags row.a || bit flags row.b

theorem prior_optional_spec (r : Usize) (a : Option Usize) :
    prior_optional r a ⦃ b => b = true ↔ before r.val a ⦄ := by
  cases a with
  | none => simp [prior_optional,before]
  | some i =>
    simp [prior_optional,before,prior_reference]

theorem operand_prior_value (flags : Flags) (a : Option Usize) (r : Nat)
    (hr : r ≤ flags.length) (ha : before r a) : operandValue flags a = some (bit flags a) := by
  cases a with
  | none => rfl
  | some i =>
    have h : i.val < flags.length := by have : i.val < r := ha; omega
    simp [operandValue,bit,h]

theorem pair_prior_value (flags : Flags) (row : ActivityRow) (r : Nat)
    (hr : r ≤ flags.length) (ha : rowBefore r row) :
    pairValue flags row.a row.b = some (rowBit flags row) := by
  unfold pairValue rowBit
  rw [operand_prior_value flags row.a r hr ha.1, operand_prior_value flags row.b r hr ha.2]

def stepPost (a : Flags) (row : ActivityRow) (r : Nat) (out : Bool × Flags) : Prop :=
  out.2.length = a.length ∧ (out.1 = true ↔ r < a.length ∧ rowBefore r row) ∧
  (∀ j < a.length, out.2.val[j]! = if out.1 = true ∧ j = r then rowBit a row else a.val[j]!)

private theorem failed_step (a : Flags) (row : ActivityRow) (r : Nat)
    (h : ¬ (r < a.length ∧ rowBefore r row)) : stepPost a row r (false,a) := by
  simp [stepPost,h]

theorem activity_step_spec (a : Flags) (row : ActivityRow) (r : Usize) :
    activity_step a row r ⦃ out => stepPost a row r.val out ⦄ := by
  unfold activity_step
  dsimp only
  split
  next h =>
    have hb : a.length ≤ r.val := by simpa using h
    apply (WP.spec_ok _).mpr
    exact failed_step _ _ _ (by omega)
  next h =>
    have hb : r.val < a.length := by simpa using h
    apply WP.spec_bind (prior_optional_spec r row.a)
    intro b hb'
    split
    next ha =>
      have ha' := hb'.mp ha
      apply WP.spec_bind (prior_optional_spec r row.b)
      intro b hb''
      split
      next hc =>
        have hrow : rowBefore r.val row := ⟨ha',hb''.mp hc⟩
        apply WP.spec_bind (pair_activity_spec a row.a row.b)
        intro v hv
        rw [pair_prior_value a row r.val (by omega) hrow] at hv
        subst v
        apply WP.spec_bind (Slice.update_spec a r (rowBit a row) hb)
        intro out ho
        subst out
        simp only [WP.spec_ok,stepPost,Slice.set,Slice.setAtNat_length,hb,hrow,true_and]
        intro j hj
        rw [Slice.getElem!_Nat_setAtNat a r.val j (rowBit a row) hb]
      next hc =>
        apply (WP.spec_ok _).mpr
        exact failed_step _ _ _ (fun h => hc (hb''.mpr h.2.2))
    next ha =>
      apply (WP.spec_ok _).mpr
      exact failed_step _ _ _ (fun h => ha (hb'.mpr h.2.1))

/-- Values of prior operands are stable under any later write. -/
theorem bit_preserved (a b : Flags) (operand : Option Usize) (r : Nat)
    (_hr : r ≤ a.length) (hprior : before r operand)
    (h : ∀ j < r, a.val[j]! = b.val[j]!) : bit a operand = bit b operand := by
  cases operand with
  | none => rfl
  | some i => exact h i.val hprior

theorem row_preserved (a b : Flags) (row : ActivityRow) (r : Nat)
    (hr : r ≤ a.length) (hprior : rowBefore r row)
    (h : ∀ j < r, a.val[j]! = b.val[j]!) : rowBit a row = rowBit b row := by
  unfold rowBit
  rw [bit_preserved a b row.a r hr hprior.1 h,bit_preserved a b row.b r hr hprior.2 h]

/-- Independent global recurrence on final flags: input flags are fixed,
    each operation uses only earlier registers, and activity is their OR. -/
def activityPrefix (original current : Flags) (rows : Rows) (inputs i : Nat) : Prop :=
  current.length = original.length ∧
  (∀ j < inputs, current.val[j]! = original.val[j]!) ∧
  ∀ j, inputs ≤ j → j < i → rowBefore j rows.val[j]! ∧
    current.val[j]! = rowBit current rows.val[j]!

def graphPost (original : Flags) (rows : Rows) (inputs : Nat) (out : Bool × Flags) : Prop :=
  out.2.length = original.length ∧
  (out.1 = true ↔ rows.length = original.length ∧ inputs ≤ original.length ∧
    ∀ j, inputs ≤ j → j < rows.length → rowBefore j rows.val[j]!) ∧
  (out.1 = true → activityPrefix original out.2 rows inputs rows.length)

theorem activity_initial (a : Flags) (rows : Rows) (inputs : Nat) :
    activityPrefix a a rows inputs inputs := by
  refine ⟨rfl,fun _ _ => rfl,?_⟩
  intro j hj hlt; omega

theorem activity_extend (original current next : Flags) (rows : Rows) (inputs i : Nat)
    (hi : inputs ≤ i) (hbound : i < original.length)
    (hp : activityPrefix original current rows inputs i)
    (hs : stepPost current rows.val[i]! i (true,next)) :
    activityPrefix original next rows inputs (i+1) := by
  obtain ⟨hlen,hinputs,hprefix⟩ := hp
  obtain ⟨hn,hs,hupdate⟩ := hs
  have hrow := (hs.mp rfl).2
  have hprev : ∀ j < i, current.val[j]! = next.val[j]! := by
    intro j hj
    have hu := hupdate j (by omega)
    simpa [show j ≠ i by omega] using hu.symm
  refine ⟨hn.trans hlen, ?_, ?_⟩
  · intro j hj
    exact (hprev j (by omega)).symm.trans (hinputs j hj)
  · intro j hj hj'
    by_cases he : j = i
    · subst j
      refine ⟨hrow, ?_⟩
      have hu := hupdate i (by omega)
      rw [show next.val[i]! = rowBit current rows.val[i]! by simpa using hu]
      exact row_preserved current next rows.val[i]! i (by omega) hrow hprev
    · obtain ⟨hr,hv⟩ := hprefix j hj (by omega)
      refine ⟨hr, ?_⟩
      rw [← hprev j (by omega), hv]
      exact row_preserved current next rows.val[j]! j (by omega) hr (fun k hk => hprev k (by omega))

private theorem activity_loop_spec (original current : Flags) (rows : Rows) (inputs : Nat) (i : Usize)
    (hlen : rows.length = original.length) (hi : inputs ≤ i.val) (hb : i.val ≤ rows.length)
    (hp : activityPrefix original current rows inputs i.val) :
    propagate_activity_loop current rows i ⦃ r => graphPost original rows inputs r ⦄ := by
  unfold propagate_activity_loop
  apply loop.spec_decr_nat (fun p : Flags × Usize => rows.length - p.2.val)
    (fun p => inputs ≤ p.2.val ∧ p.2.val ≤ rows.length ∧ activityPrefix original p.1 rows inputs p.2.val)
    _ _ _ ?_ ⟨hi,hb,hp⟩
  rintro ⟨current,i⟩ ⟨hi,hb,hp⟩
  dsimp only at hi hb hp ⊢
  unfold propagate_activity_loop.body
  dsimp only
  split
  next h =>
    have hlt : i.val < rows.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec rows i hlt)
    intro row hr
    have hr' : row = rows.val[i.val]! := by rw [hr,getElem!_pos rows.val i.val hlt]
    clear hr
    subst row
    apply WP.spec_bind (activity_step_spec current rows.val[i.val]! i)
    rintro ⟨valid,next⟩ hs
    change (if valid = true then (do let k ← i + 1#usize; ok (cont (next,k)))
      else ok (done (false,next))) ⦃ r => _ ⦄
    split
    next ht =>
      have hs' : stepPost current rows.val[i.val]! i.val (true,next) := by simpa only [ht] using hs
      have hm : i.val + (1#usize).val ≤ Usize.max := by have := rows.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
      intro k hk
      have hk' : k.val = i.val+1 := by simpa using hk
      simp only [WP.spec_ok]
      exact ⟨⟨by omega,by omega,by simpa only [hk'] using activity_extend original current next rows inputs i.val hi (by omega) hp hs'⟩,by omega⟩
    next hf =>
      simp only [WP.spec_ok]
      refine ⟨hs.1.trans hp.1, ?_, by intro h; cases h⟩
      constructor
      · intro h; cases h
      · intro hall
        have hslen := hp.1
        exact False.elim (hf (hs.2.1.mpr ⟨by omega,hall.2.2 i.val hi hlt⟩))
  next h =>
    have hn : ¬ i.val < rows.length := by simpa using h
    have he : i.val = rows.length := by omega
    simp only [WP.spec_ok,graphPost,true_iff,true_implies]
    refine ⟨hp.1, ⟨hlen, by omega, ?_⟩, ?_⟩
    · intro j hj hj'; exact (hp.2.2 j hj (by omega)).1
    · simpa only [he] using hp

theorem propagate_activity_spec (original : Flags) (rows : Rows) (inputs : Usize) :
    propagate_activity original rows inputs ⦃ r => graphPost original rows inputs.val r ⦄ := by
  unfold propagate_activity
  dsimp only
  split
  next h =>
    have hn : original.length ≠ rows.length := by simpa using h
    simp [graphPost,Ne.symm hn]
  next h =>
    have he : rows.length = original.length := by
      have he' : original.length = rows.length := by simpa using h
      exact he'.symm
    split
    next h =>
      have hb : original.length < inputs.val := by simpa using h
      simp [graphPost,show ¬ inputs.val ≤ original.length by omega]
    next h =>
      have hb : inputs.val ≤ original.length := by simp at h; omega
      exact activity_loop_spec original original rows inputs.val inputs he (by omega) (by omega) (activity_initial original rows _)

/-- Any two admitted activity tables with the same input flags agree on
    every computed register. This gives semantic uniqueness by SSA induction. -/
theorem activity_unique (original a b : Flags) (rows : Rows) (inputs : Nat)
    (ha : graphPost original rows inputs (true,a)) (hb : graphPost original rows inputs (true,b))
    (j : Nat) (hj : j < rows.length) : a.val[j]! = b.val[j]! := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j < inputs
    · exact ((ha.2.2 rfl).2.1 j h).trans (((hb.2.2 rfl).2.1 j h).symm)
    · have hge : inputs ≤ j := by omega
      obtain ⟨hrow,hva⟩ := (ha.2.2 rfl).2.2 j hge hj
      obtain ⟨_,hvb⟩ := (hb.2.2 rfl).2.2 j hge hj
      rw [hva,hvb]
      have hlen := ha.1
      change a.length = original.length at hlen
      have hlen' := (ha.2.1.mp rfl).1
      exact row_preserved a b rows.val[j]! j (by omega) hrow (fun k hk => ih k hk (by omega))

end AxiomADResearch.NativeV4GraphActivity
