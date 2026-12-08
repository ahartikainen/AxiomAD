import NativeV4ReadEvents
import NativeV4GraphActivity

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4ForwardLifetimes
open native_guards AxiomADResearch.NativeV4ReadEvents AxiomADResearch.NativeV4GraphActivity

local instance : Inhabited ActivityRow := ⟨⟨none,none⟩⟩

def names (a : Option Usize) (j : Nat) : Prop :=
  match a with
  | none => False
  | some i => j = i.val

def readsRegister (row : ActivityRow) (j : Nat) : Prop := names row.a j ∨ names row.b j

-- The propositions are decidable; keep the definitions transparent for the
-- specification fingerprints rather than locking implementation proof terms.
local instance (a : Option Usize) (j : Nat) : Decidable (names a j) := by cases a <;> unfold names <;> infer_instance
local instance (row : ActivityRow) (j : Nat) : Decidable (readsRegister row j) := by unfold readsRegister; infer_instance

def optionalPost (a : LastUses) (operand : Option Usize) (event : Usize) (out : Bool × LastUses) : Prop :=
  out.2.length = a.length ∧ (out.1 = true ↔ before a.length operand) ∧
  ∀ j < a.length, out.2.val[j]!.val = if names operand j then max a.val[j]!.val event.val else a.val[j]!.val

theorem retain_optional_spec (a : LastUses) (operand : Option Usize) (event : Usize) :
    retain_optional a operand event ⦃ r => optionalPost a operand event r ⦄ := by
  cases operand with
  | none => simp [retain_optional,optionalPost,before,names]
  | some reg =>
    simp only [retain_optional]
    apply WP.spec_mono (retain_read_spec a ⟨reg,event⟩)
    intro r h
    exact h

theorem before_mono (a : Option Usize) (i j : Nat) (hi : i ≤ j) (ha : before i a) : before j a := by
  cases a with
  | none => trivial
  | some r => exact Nat.lt_of_lt_of_le ha hi

def forwardStepPost (a : LastUses) (row : ActivityRow) (register : Usize) (out : Bool × LastUses) : Prop :=
  out.2.length = a.length ∧ (out.1 = true ↔ register.val < a.length ∧ rowBefore register.val row) ∧
  (out.1 = true → ∀ j < a.length,
    out.2.val[j]!.val = if readsRegister row j then max a.val[j]!.val register.val else a.val[j]!.val)

private theorem failed_step (a : LastUses) (row : ActivityRow) (register : Usize)
    (h : ¬ (register.val < a.length ∧ rowBefore register.val row)) :
    forwardStepPost a row register (false,a) := by simp [forwardStepPost,h]

theorem forward_step_spec (a : LastUses) (row : ActivityRow) (r : Usize) :
    forward_step a row r ⦃ out => forwardStepPost a row r out ⦄ := by
  unfold forward_step
  dsimp only
  split
  next h =>
    have hb : a.length ≤ r.val := by simpa using h
    exact (WP.spec_ok _).mpr (failed_step _ _ _ (by omega))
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
        apply WP.spec_bind (retain_optional_spec a row.a r)
        rintro ⟨accepted,middle⟩ hm
        change (if accepted = true then retain_optional middle row.b r else ok (false,middle)) ⦃ out => _ ⦄
        have ht : accepted = true := hm.2.1.mpr (before_mono row.a r.val a.length (by omega) hrow.1)
        rw [ite_eq_left ht]
        apply WP.spec_mono (retain_optional_spec middle row.b r)
        intro out ho
        have hlen : middle.length = a.length := hm.1
        have hbt : out.1 = true := ho.2.1.mpr (before_mono row.b r.val middle.length (by omega) hrow.2)
        refine ⟨ho.1.trans hlen,⟨fun _ => ⟨hb,hrow⟩,fun _ => hbt⟩,?_⟩
        intro _ j hj
        have h1 := hm.2.2 j hj
        have h2 := ho.2.2 j (by omega)
        change middle.val[j]!.val = _ at h1
        rw [h2,h1]
        by_cases hA : names row.a j <;> by_cases hB : names row.b j <;> simp [hA,hB,readsRegister]
      next hc => exact (WP.spec_ok _).mpr (failed_step _ _ _ (fun h => hc (hb''.mpr h.2.2)))
    next ha => exact (WP.spec_ok _).mpr (failed_step _ _ _ (fun h => ha (hb'.mpr h.2.1)))

/-- Exact last-use assignment through a prefix of graph rows (before the
    final output read). No dependency may refer to a non-prior register. -/
def forwardPrefix (a b : LastUses) (rows : Rows) (inputs i : Nat) : Prop :=
  b.length = a.length ∧
  (∀ k, inputs ≤ k → k < i → rowBefore k rows.val[k]!) ∧
  ∀ j < a.length,
    a.val[j]!.val ≤ b.val[j]!.val ∧
    (∀ k, inputs ≤ k → k < i → readsRegister rows.val[k]! j → k ≤ b.val[j]!.val) ∧
    (b.val[j]!.val = a.val[j]!.val ∨ ∃ k, inputs ≤ k ∧ k < i ∧ readsRegister rows.val[k]! j ∧ b.val[j]!.val = k)

def forwardPost (a : LastUses) (rows : Rows) (inputs : Nat) (output : Usize) (out : Bool × LastUses) : Prop :=
  out.2.length = a.length ∧
  (out.1 = true ↔ rows.length = a.length ∧ inputs ≤ a.length ∧ output.val < a.length ∧
    ∀ k, inputs ≤ k → k < rows.length → rowBefore k rows.val[k]!) ∧
  (out.1 = true → ∃ mid : LastUses, forwardPrefix a mid rows inputs rows.length ∧
    ∀ j < a.length, out.2.val[j]!.val = if j = output.val then max mid.val[j]!.val rows.length else mid.val[j]!.val)

theorem forward_initial (a : LastUses) (rows : Rows) (inputs : Nat) : forwardPrefix a a rows inputs inputs := by
  refine ⟨rfl,?_,?_⟩
  · intro k hk hk'; omega
  · intro j hj; exact ⟨Nat.le_refl _,fun k hk hk' => False.elim (by omega),Or.inl rfl⟩

theorem forward_extend (a b c : LastUses) (rows : Rows) (inputs : Nat) (i : Usize)
    (hi : inputs ≤ i.val) (hp : forwardPrefix a b rows inputs i.val)
    (hs : forwardStepPost b rows.val[i.val]! i (true,c)) :
    forwardPrefix a c rows inputs (i.val+1) := by
  obtain ⟨hb,hprior,hprefix⟩ := hp
  obtain ⟨hc,hs,hupdate⟩ := hs
  have hrow := (hs.mp rfl).2
  refine ⟨hc.trans hb,?_,?_⟩
  · intro k hk hk'
    by_cases he : k = i.val
    · simpa [he] using hrow
    · exact hprior k hk (by omega)
  · intro j hj
    obtain ⟨hbase,hupper,hwit⟩ := hprefix j hj
    have hv := hupdate rfl j (by omega)
    change c.val[j]!.val = _ at hv
    by_cases hread : readsRegister rows.val[i.val]! j
    · rw [ite_eq_left hread] at hv
      refine ⟨by omega,?_,?_⟩
      · intro k hk hk' huse
        by_cases he : k = i.val
        · omega
        · have hu := hupper k hk (by omega) huse; omega
      · by_cases hm : b.val[j]!.val ≤ i.val
        · exact Or.inr ⟨i.val,hi,by omega,hread,by omega⟩
        · have he : c.val[j]!.val = b.val[j]!.val := by omega
          rw [he]
          rcases hwit with hw | ⟨k,hk,hk',hu,he⟩
          · exact Or.inl hw
          · exact Or.inr ⟨k,hk,by omega,hu,he⟩
    · rw [ite_eq_right hread] at hv
      refine ⟨by omega,?_,?_⟩
      · intro k hk hk' huse
        have hne : k ≠ i.val := by intro he; subst k; exact hread huse
        have hu := hupper k hk (by omega) huse; omega
      · rw [hv]
        rcases hwit with hw | ⟨k,hk,hk',hu,he⟩
        · exact Or.inl hw
        · exact Or.inr ⟨k,hk,by omega,hu,he⟩

private theorem forward_loop_spec (a b : LastUses) (rows : Rows) (inputs : Nat) (output i : Usize)
    (hlen : rows.length = a.length) (ho : output.val < a.length)
    (hi : inputs ≤ i.val) (hb : i.val ≤ rows.length) (hp : forwardPrefix a b rows inputs i.val) :
    forward_lifetimes_loop b rows output i ⦃ r => forwardPost a rows inputs output r ⦄ := by
  unfold forward_lifetimes_loop
  apply loop.spec_decr_nat (fun p : LastUses × Usize => rows.length-p.2.val)
    (fun p => inputs ≤ p.2.val ∧ p.2.val ≤ rows.length ∧ forwardPrefix a p.1 rows inputs p.2.val)
    _ _ _ ?_ ⟨hi,hb,hp⟩
  rintro ⟨b,i⟩ ⟨hi,hb,hp⟩
  dsimp only at hi hb hp ⊢
  unfold forward_lifetimes_loop.body
  dsimp only
  split
  next h =>
    have hlt : i.val < rows.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec rows i hlt)
    intro row hr
    have hr' : row = rows.val[i.val]! := by rw [hr,getElem!_pos rows.val i.val hlt]
    clear hr; subst row
    apply WP.spec_bind (forward_step_spec b rows.val[i.val]! i)
    rintro ⟨valid,c⟩ hs
    change (if valid = true then (do let k ← i + 1#usize; ok (cont (c,k)))
      else ok (done (false,c))) ⦃ r => _ ⦄
    split
    next ht =>
      have hs' : forwardStepPost b rows.val[i.val]! i (true,c) := by simpa only [ht] using hs
      have hm : i.val + (1#usize).val ≤ Usize.max := by have := rows.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
      intro next hn
      have hn' : next.val = i.val+1 := by simpa using hn
      simp only [WP.spec_ok]
      exact ⟨⟨by omega,by omega,by simpa only [hn'] using forward_extend a b c rows inputs i hi hp hs'⟩,by omega⟩
    next hf =>
      simp only [WP.spec_ok]
      refine ⟨hs.1.trans hp.1, ?_, by intro h; cases h⟩
      constructor
      · intro h; cases h
      · intro hall
        have hbl := hp.1
        exact False.elim (hf (hs.2.1.mpr ⟨by omega,hall.2.2.2 i.val hi hlt⟩))
  next h =>
    have hn : ¬ i.val < rows.length := by simpa using h
    have he : i.val = rows.length := by omega
    apply WP.spec_bind (retain_read_spec b ⟨output,Slice.len rows⟩)
    rintro ⟨valid,c⟩ hs
    change ok (done (valid,c)) ⦃ r => _ ⦄
    simp only [WP.spec_ok]
    have hv : valid = true := hs.2.1.mpr (by change output.val < b.length; have := hp.1; omega)
    have hprefix : forwardPrefix a b rows inputs rows.length := by simpa only [he] using hp
    refine ⟨hs.1.trans hp.1,⟨fun _ => ⟨hlen,by omega,ho,?_⟩,fun _ => hv⟩,?_⟩
    · exact hprefix.2.1
    · intro _
      refine ⟨b,hprefix,?_⟩
      intro j hj
      have h := hs.2.2 j (by have := hp.1; omega)
      simpa only [Slice.len_val] using h

theorem forward_lifetimes_spec (a : LastUses) (rows : Rows) (inputs output : Usize) :
    forward_lifetimes a rows inputs output ⦃ r => forwardPost a rows inputs.val output r ⦄ := by
  unfold forward_lifetimes
  dsimp only
  split
  next h =>
    have hn : a.length ≠ rows.length := by simpa using h
    simp [forwardPost,Ne.symm hn]
  next h =>
    have he : rows.length = a.length := by
      have hh : a.length = rows.length := by simpa using h
      exact hh.symm
    split
    next h =>
      have hb : a.length < inputs.val := by simpa using h
      simp [forwardPost,show ¬ inputs.val ≤ a.length by omega]
    next h =>
      have hi : inputs.val ≤ a.length := by simp at h; omega
      split
      next h =>
        have hb : a.length ≤ output.val := by simpa using h
        simp [forwardPost,show ¬ output.val < a.length by omega]
      next h =>
        have ho : output.val < a.length := by simpa using h
        exact forward_loop_spec a a rows inputs.val output inputs he ho (by omega) (by omega) (forward_initial a rows _)

theorem forward_operand_retained (a b : LastUses) (rows : Rows) (inputs : Nat) (output : Usize)
    (h : forwardPost a rows inputs output (true,b)) (j k : Nat) (hj : j < a.length)
    (hk : inputs ≤ k) (hkl : k < rows.length) (hread : readsRegister rows.val[k]! j) : k ≤ b.val[j]!.val := by
  obtain ⟨mid,hp,hupdate⟩ := h.2.2 rfl
  have hu := (hp.2.2 j hj).2.1 k hk hkl hread
  have hv := hupdate j hj
  change b.val[j]!.val = _ at hv
  split at hv <;> omega

theorem forward_output_retained (a b : LastUses) (rows : Rows) (inputs : Nat) (output : Usize)
    (h : forwardPost a rows inputs output (true,b)) : rows.length ≤ b.val[output.val]!.val := by
  obtain ⟨mid,hp,hupdate⟩ := h.2.2 rfl
  have hv := hupdate output.val (h.2.1.mp rfl).2.2.1
  change b.val[output.val]!.val = _ at hv
  rw [ite_eq_left rfl] at hv
  omega

theorem forward_least (a b : LastUses) (rows : Rows) (inputs : Nat) (output : Usize)
    (h : forwardPost a rows inputs output (true,b)) (j bound : Nat) (hj : j < a.length)
    (hbase : a.val[j]!.val ≤ bound) (houtput : j = output.val → rows.length ≤ bound)
    (hall : ∀ k, inputs ≤ k → k < rows.length → readsRegister rows.val[k]! j → k ≤ bound) :
    b.val[j]!.val ≤ bound := by
  obtain ⟨mid,hp,hupdate⟩ := h.2.2 rfl
  have hm : mid.val[j]!.val ≤ bound := by
    rcases (hp.2.2 j hj).2.2 with he | ⟨k,hk,hk',hu,he⟩
    · omega
    · have := hall k hk hk' hu; omega
  have hv := hupdate j hj
  change b.val[j]!.val = _ at hv
  by_cases he : j = output.val
  · rw [ite_eq_left he] at hv; have := houtput he; omega
  · rw [ite_eq_right he] at hv; omega

end AxiomADResearch.NativeV4ForwardLifetimes
