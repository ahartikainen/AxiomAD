import NativeV4ReverseReads

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4ReverseLifetimes
open native_guards AxiomADResearch.NativeV4Admission AxiomADResearch.NativeV4GraphActivity
open AxiomADResearch.NativeV4ActivityEvents AxiomADResearch.NativeV4ReadEvents
open AxiomADResearch.NativeV4ForwardLifetimes AxiomADResearch.NativeV4ReverseArrivals
open AxiomADResearch.NativeV4ReverseReads

abbrev Policies := Slice PrimalReadKind
local instance : Inhabited ActivityRow := ⟨⟨none,none⟩⟩
local instance : Inhabited PrimalReadKind := ⟨.None⟩
local instance (a : Option Usize) (j : Nat) : Decidable (names a j) := by cases a <;> unfold names <;> infer_instance
local instance (row : ActivityRow) (j : Nat) : Decidable (readsRegister row j) := by unfold readsRegister; infer_instance
local instance (kind : PrimalReadKind) (row : ActivityRow) (r j : Nat) (aa ab : Bool) : Decidable (needed kind row r j aa ab) := by
  cases kind <;> unfold needed <;> infer_instance
local instance (first : Arrivals) (r : Nat) : Decidable (reached first r) := by unfold reached; infer_instance

/-- Read-set contract for two optional operands. -/
def pairPost (a : LastUses) (selected : ActivityRow) (event : Usize) (out : Bool × LastUses) : Prop :=
  out.2.length = a.length ∧ (out.1 = true ↔ rowBefore a.length selected) ∧
  (out.1 = true → ∀ j < a.length, out.2.val[j]!.val =
    if readsRegister selected j then max a.val[j]!.val event.val else a.val[j]!.val)

theorem retain_pair_spec (a : LastUses) (selected : ActivityRow) (event : Usize) :
    retain_pair a selected event ⦃ out => pairPost a selected event out ⦄ := by
  unfold retain_pair
  apply WP.spec_bind (retain_optional_spec a selected.a event)
  rintro ⟨valid,mid⟩ hm
  change (if valid = true then retain_optional mid selected.b event else ok (false,mid)) ⦃ out => _ ⦄
  split
  next ht =>
    have ha := hm.2.1.mp ht
    apply WP.spec_mono (retain_optional_spec mid selected.b event)
    intro out ho
    refine ⟨ho.1.trans hm.1,⟨fun h => ⟨ha,by simpa only [hm.1] using ho.2.1.mp h⟩,
      fun h => ho.2.1.mpr (by simpa only [hm.1] using h.2)⟩,?_⟩
    intro _ j hj
    have h1 := hm.2.2 j hj
    have hlen : mid.length = a.length := hm.1
    have h2 := ho.2.2 j (by omega)
    change mid.val[j]!.val = _ at h1
    rw [h2,h1]
    by_cases hA : names selected.a j <;> by_cases hB : names selected.b j <;> simp [hA,hB,readsRegister]
  next hf =>
    apply (WP.spec_ok _).mpr
    refine ⟨hm.1,⟨?_,?_⟩,?_⟩
    · intro h; cases h
    · intro h; exact False.elim (hf (hm.2.1.mpr h.1))
    · intro h; cases h

private theorem selected_before (row : ActivityRow) (n r : Nat) (h : r < n)
    (hr : ∀ j, readsRegister row j → j ≤ r) : rowBefore n row := by
  constructor
  · cases ha : row.a with
    | none => simp [before]
    | some a =>
      have := hr a.val (Or.inl (by simp [names,ha]))
      simp [before]; omega
  · cases hb : row.b with
    | none => simp [before]
    | some b =>
      have := hr b.val (Or.inr (by simp [names,hb]))
      simp [before]; omega

/-- A read is required exactly when the instruction has a reverse arrival and
    its normalized policy selects that register using the supplied activity. -/
def reverseNeeded (first : Arrivals) (active : Flags) (row : ActivityRow)
    (kind : PrimalReadKind) (r j : Nat) : Prop :=
  reached first r ∧ needed kind row r j (bit active row.a) (bit active row.b)

local instance (first : Arrivals) (active : Flags) (row : ActivityRow) (kind : PrimalReadKind)
    (r j : Nat) : Decidable (reverseNeeded first active row kind r j) := by unfold reverseNeeded; infer_instance

def readStepPost (a : LastUses) (first : Arrivals) (active : Flags) (row : ActivityRow)
    (kind : PrimalReadKind) (r : Nat) (out : Bool × LastUses) : Prop :=
  out.2.length = a.length ∧
  (out.1 = true ↔ first.length = a.length ∧ active.length = a.length ∧ r < a.length ∧
    rowBefore r row ∧ a.length ≤ 1000000) ∧
  (out.1 = true → ∀ j < a.length, out.2.val[j]!.val =
    if reverseNeeded first active row kind r j then max a.val[j]!.val (2*a.length-r) else a.val[j]!.val)

private theorem failed_step (a : LastUses) (first : Arrivals) (active : Flags) (row : ActivityRow)
    (kind : PrimalReadKind) (r : Nat)
    (h : ¬ (first.length = a.length ∧ active.length = a.length ∧ r < a.length ∧ rowBefore r row ∧ a.length ≤ 1000000)) :
    readStepPost a first active row kind r (false,a) := by simp [readStepPost,h]

theorem reverse_read_step_spec (a : LastUses) (first : Arrivals) (active : Flags) (row : ActivityRow)
    (kind : PrimalReadKind) (r : Usize) :
    reverse_read_step a first active row kind r ⦃ out => readStepPost a first active row kind r.val out ⦄ := by
  unfold reverse_read_step
  dsimp only
  split
  next h =>
    have hb : first.length ≠ a.length := by simpa using h
    exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ _ (by simp [hb]))
  next h =>
    have hf : first.length = a.length := by simpa using h
    split
    next h =>
      have hb : active.length ≠ a.length := by simpa using h
      exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ _ (by simp [hb]))
    next h =>
      have ha : active.length = a.length := by simpa using h
      split
      next h =>
        have hb : a.length ≤ r.val := by simpa using h
        exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ _ (by omega))
      next h =>
        have hr : r.val < a.length := by simpa using h
        apply WP.spec_bind (prior_optional_spec r row.a)
        intro b hb
        split
        next ht =>
          have hA := hb.mp ht
          apply WP.spec_bind (prior_optional_spec r row.b)
          intro b hb'
          split
          next ht' =>
            have hrow : rowBefore r.val row := ⟨hA,hb'.mp ht'⟩
            apply WP.spec_bind (reverse_event_spec (Slice.len a) r)
            intro event he
            cases event with
            | none =>
              have hc : 1000000 < a.length ∨ a.length ≤ r.val := by simpa using he
              exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ _ (by omega))
            | some e =>
              have he' : a.length ≤ 1000000 ∧ r.val < a.length ∧ e.val = 2*a.length-r.val := by simpa using he
              apply WP.spec_bind (Slice.index_usize_spec first r (by omega))
              intro old ho
              have hidx : r.val < first.length := by omega
              have ho' : old = first.val[r.val]! := by rw [ho,getElem!_pos first.val r.val (by simpa using hidx)]
              cases old with
              | none =>
                have hn : ¬ reached first r.val := by unfold reached; rw [← ho']; simp
                exact (WP.spec_ok _).mpr ⟨rfl,⟨fun _ => ⟨hf,ha,hr,hrow,he'.1⟩,fun _ => rfl⟩,
                  by intro _ j _; simp [reverseNeeded,hn]⟩
              | some old =>
                have hreach : reached first r.val := by unfold reached; rw [← ho']; simp
                dsimp only
                apply WP.spec_bind (operand_activity_spec active row.a)
                intro aa haa
                rw [operand_prior_value active row.a r.val (by omega) hrow.1] at haa
                subst aa
                dsimp only
                apply WP.spec_bind (operand_activity_spec active row.b)
                intro ab hab
                rw [operand_prior_value active row.b r.val (by omega) hrow.2] at hab
                subst ab
                dsimp only
                apply WP.spec_bind (reverse_primal_reads_spec kind row r (bit active row.a) (bit active row.b))
                intro selected hs
                have hbounds : ∀ j, readsRegister selected j → j ≤ r.val := by
                  intro j hj
                  have hn := (hs j).mp hj
                  cases kind with
                  | None => exact False.elim hn
                  | Cross =>
                    rcases hn with ⟨_,h⟩ | ⟨_,h⟩
                    · cases hA' : row.a <;> simp [names,hA'] at h
                      have hh := hrow.1; simp [before,hA'] at hh; omega
                    · cases hB' : row.b <;> simp [names,hB'] at h
                      have hh := hrow.2; simp [before,hB'] at hh; omega
                  | First =>
                    cases hA' : row.a <;> simp [needed,names,hA'] at hn
                    have hh := hrow.1; simp [before,hA'] at hh; omega
                  | Output => exact Nat.le_of_eq hn
                apply WP.spec_mono (retain_pair_spec a selected e)
                intro out hout
                have ht : out.1 = true := hout.2.1.mpr (selected_before selected a.length r.val hr hbounds)
                refine ⟨hout.1,⟨fun _ => ⟨hf,ha,hr,hrow,he'.1⟩,fun _ => ht⟩,?_⟩
                intro _ j hj
                have h := hout.2.2 ht j hj
                rw [h,he'.2.2]
                by_cases hread : readsRegister selected j
                · simp [hread,reverseNeeded,hreach,(hs j).mp hread]
                · have hn : ¬ needed kind row r.val j (bit active row.a) (bit active row.b) := fun h => hread ((hs j).mpr h)
                  simp [hread,reverseNeeded,hn]
          next ht' => exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ _ (fun h => ht' (hb'.mpr h.2.2.2.1.2)))
        next ht => exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ _ (fun h => ht (hb.mpr h.2.2.2.1.1)))

/-- The scan is an exact pointwise maximum of the forward expiration and
    every required reverse read in the processed descriptor prefix. -/
def reversePrefix (a b : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs i : Nat) : Prop :=
  b.length = a.length ∧
  (∀ k, inputs ≤ k → k < i → rowBefore k rows.val[k]!) ∧
  ∀ j < a.length,
    a.val[j]!.val ≤ b.val[j]!.val ∧
    (∀ k, inputs ≤ k → k < i → reverseNeeded first active rows.val[k]! kinds.val[k]! k j →
      2*a.length-k ≤ b.val[j]!.val) ∧
    (b.val[j]!.val = a.val[j]!.val ∨ ∃ k, inputs ≤ k ∧ k < i ∧
      reverseNeeded first active rows.val[k]! kinds.val[k]! k j ∧ b.val[j]!.val = 2*a.length-k)

def reversePost (a : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs : Nat) (out : Bool × LastUses) : Prop :=
  out.2.length = a.length ∧
  (out.1 = true ↔ a.length = rows.length ∧ first.length = rows.length ∧ active.length = rows.length ∧
    kinds.length = rows.length ∧ inputs ≤ rows.length ∧ rows.length ≤ 1000000 ∧
    ∀ k, inputs ≤ k → k < rows.length → rowBefore k rows.val[k]!) ∧
  (out.1 = true → reversePrefix a out.2 first active rows kinds inputs rows.length)

theorem reverse_initial (a : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs : Nat) : reversePrefix a a first active rows kinds inputs inputs := by
  refine ⟨rfl,?_,?_⟩
  · intro k hk hk'; omega
  · intro j _; exact ⟨Nat.le_refl _,fun k hk hk' => False.elim (by omega),Or.inl rfl⟩

theorem reverse_extend (a b c : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs i : Nat) (hi : inputs ≤ i)
    (hp : reversePrefix a b first active rows kinds inputs i)
    (hs : readStepPost b first active rows.val[i]! kinds.val[i]! i (true,c)) :
    reversePrefix a c first active rows kinds inputs (i+1) := by
  obtain ⟨hb,hprior,hprefix⟩ := hp
  obtain ⟨hc,hs,hupdate⟩ := hs
  have hrow := (hs.mp rfl).2.2.2.1
  refine ⟨hc.trans hb,?_,?_⟩
  · intro k hk hk'
    by_cases he : k = i
    · simpa [he] using hrow
    · exact hprior k hk (by omega)
  · intro j hj
    obtain ⟨hbase,hupper,hwit⟩ := hprefix j hj
    have hv := hupdate rfl j (by omega)
    change c.val[j]!.val = _ at hv
    rw [hb] at hv
    by_cases hread : reverseNeeded first active rows.val[i]! kinds.val[i]! i j
    · rw [ite_eq_left hread] at hv
      refine ⟨by omega,?_,?_⟩
      · intro k hk hk' huse
        by_cases he : k = i
        · omega
        · have hu := hupper k hk (by omega) huse; omega
      · by_cases hm : b.val[j]!.val ≤ 2*a.length-i
        · exact Or.inr ⟨i,hi,by omega,hread,by omega⟩
        · have he : c.val[j]!.val = b.val[j]!.val := by omega
          rw [he]
          rcases hwit with hw | ⟨k,hk,hk',hu,he⟩
          · exact Or.inl hw
          · exact Or.inr ⟨k,hk,by omega,hu,he⟩
    · rw [ite_eq_right hread] at hv
      refine ⟨by omega,?_,?_⟩
      · intro k hk hk' huse
        have hne : k ≠ i := by intro he; subst k; exact hread huse
        have hu := hupper k hk (by omega) huse; omega
      · rw [hv]
        rcases hwit with hw | ⟨k,hk,hk',hu,he⟩
        · exact Or.inl hw
        · exact Or.inr ⟨k,hk,by omega,hu,he⟩

private theorem reverse_loop_spec (a b : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs : Nat) (n i : Usize)
    (hn : n.val = rows.length) (ha : a.length = rows.length) (hf : first.length = rows.length)
    (hact : active.length = rows.length) (hk : kinds.length = rows.length) (hc : rows.length ≤ 1000000)
    (hi : inputs ≤ i.val) (hb : i.val ≤ rows.length)
    (hp : reversePrefix a b first active rows kinds inputs i.val) :
    reverse_lifetimes_loop b first active rows kinds n i ⦃ r => reversePost a first active rows kinds inputs r ⦄ := by
  unfold reverse_lifetimes_loop
  apply loop.spec_decr_nat (fun p : LastUses × Usize => rows.length-p.2.val)
    (fun p => inputs ≤ p.2.val ∧ p.2.val ≤ rows.length ∧ reversePrefix a p.1 first active rows kinds inputs p.2.val)
    _ _ _ ?_ ⟨hi,hb,hp⟩
  rintro ⟨b,i⟩ ⟨hi,hb,hp⟩
  dsimp only at hi hb hp ⊢
  unfold reverse_lifetimes_loop.body
  split
  next h =>
    have hlt : i.val < rows.length := by have hh : i.val < n.val := h; omega
    apply WP.spec_bind (Slice.index_usize_spec rows i hlt)
    intro row hr
    have hr' : row = rows.val[i.val]! := by rw [hr,getElem!_pos rows.val i.val hlt]
    clear hr; subst row
    have hkind : i.val < kinds.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec kinds i hkind)
    intro kind hkind'
    have hkind'' : kind = kinds.val[i.val]! := by rw [hkind',getElem!_pos kinds.val i.val (by simpa using hkind)]
    clear hkind'; subst kind
    apply WP.spec_bind (reverse_read_step_spec b first active rows.val[i.val]! kinds.val[i.val]! i)
    rintro ⟨valid,c⟩ hs
    change (if valid = true then (do let k ← i + 1#usize; ok (cont (c,k)))
      else ok (done (false,c))) ⦃ r => _ ⦄
    split
    next ht =>
      have hs' : readStepPost b first active rows.val[i.val]! kinds.val[i.val]! i.val (true,c) := by simpa only [ht] using hs
      have hm : i.val + (1#usize).val ≤ Usize.max := by have := rows.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
      intro next hnext
      have hnext' : next.val = i.val+1 := by simpa using hnext
      simp only [WP.spec_ok]
      exact ⟨⟨by omega,by omega,by simpa only [hnext'] using reverse_extend a b c first active rows kinds inputs i.val hi hp hs'⟩,by omega⟩
    next hf' =>
      simp only [WP.spec_ok]
      refine ⟨hs.1.trans hp.1, ?_, by intro h; cases h⟩
      constructor
      · intro h; cases h
      · intro hall
        have hbl := hp.1
        exact False.elim (hf' (hs.2.1.mpr ⟨by omega,by omega,by omega,hall.2.2.2.2.2.2 i.val hi hlt,by omega⟩))
  next h =>
    have hh : ¬ i.val < n.val := h
    have he : i.val = rows.length := by omega
    have hprefix : reversePrefix a b first active rows kinds inputs rows.length := by simpa only [he] using hp
    exact (WP.spec_ok _).mpr ⟨hp.1,⟨fun _ => ⟨ha,hf,hact,hk,by omega,hc,hprefix.2.1⟩,fun _ => rfl⟩,fun _ => hprefix⟩

private theorem failed_scan (a : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs : Nat)
    (h : ¬ (a.length = rows.length ∧ first.length = rows.length ∧ active.length = rows.length ∧
      kinds.length = rows.length ∧ inputs ≤ rows.length ∧ rows.length ≤ 1000000 ∧
      ∀ k, inputs ≤ k → k < rows.length → rowBefore k rows.val[k]!)) :
    reversePost a first active rows kinds inputs (false,a) := by
  refine ⟨rfl,⟨?_,?_⟩,?_⟩
  · intro hf; cases hf
  · intro hh; exact False.elim (h hh)
  · intro hf; cases hf

theorem reverse_lifetimes_spec (a : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs : Usize) :
    reverse_lifetimes a first active rows kinds inputs ⦃ out => reversePost a first active rows kinds inputs.val out ⦄ := by
  unfold reverse_lifetimes
  dsimp only
  split
  next h =>
    have hn : a.length ≠ rows.length := by simpa using h
    exact (WP.spec_ok _).mpr (failed_scan _ _ _ _ _ _ (by simp [hn]))
  next h =>
    have ha : a.length = rows.length := by simpa using h
    split
    next h =>
      have hn : first.length ≠ rows.length := by simpa using h
      exact (WP.spec_ok _).mpr (failed_scan _ _ _ _ _ _ (by simp [hn]))
    next h =>
      have hf : first.length = rows.length := by simpa using h
      split
      next h =>
        have hn : active.length ≠ rows.length := by simpa using h
        exact (WP.spec_ok _).mpr (failed_scan _ _ _ _ _ _ (by simp [hn]))
      next h =>
        have hact : active.length = rows.length := by simpa using h
        split
        next h =>
          have hn : kinds.length ≠ rows.length := by simpa using h
          exact (WP.spec_ok _).mpr (failed_scan _ _ _ _ _ _ (by simp [hn]))
        next h =>
          have hk : kinds.length = rows.length := by simpa using h
          split
          next h =>
            have hn : rows.length < inputs.val := by simpa using h
            exact (WP.spec_ok _).mpr (failed_scan _ _ _ _ _ _ (by omega))
          next h =>
            have hi : inputs.val ≤ rows.length := by simpa using h
            split
            next h =>
              have hn : 1000000 < rows.length := by simpa [LIMIT] using h
              exact (WP.spec_ok _).mpr (failed_scan _ _ _ _ _ _ (by omega))
            next h =>
              have hc : rows.length ≤ 1000000 := by simpa [LIMIT] using h
              exact reverse_loop_spec a a first active rows kinds inputs.val (Slice.len rows) inputs
                (by simp) ha hf hact hk hc (by omega) hi (reverse_initial a first active rows kinds _)

/-- A successful scan covers every reached instruction's required read. -/
theorem reverse_operand_retained (a b : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs r j : Nat)
    (h : reversePost a first active rows kinds inputs (true,b))
    (hi : inputs ≤ r) (hr : r < rows.length) (hj : j < a.length)
    (hread : reverseNeeded first active rows.val[r]! kinds.val[r]! r j) :
    2*a.length-r ≤ b.val[j]!.val := (h.2.2 rfl).2.2 j hj |>.2.1 r hi hr hread

theorem reverse_no_shorten (a b : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs j : Nat) (h : reversePost a first active rows kinds inputs (true,b))
    (hj : j < a.length) : a.val[j]!.val ≤ b.val[j]!.val := (h.2.2 rfl).2.2 j hj |>.1

theorem reverse_least (a b : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs j bound : Nat) (h : reversePost a first active rows kinds inputs (true,b))
    (hj : j < a.length) (hbase : a.val[j]!.val ≤ bound)
    (hall : ∀ k, inputs ≤ k → k < rows.length → reverseNeeded first active rows.val[k]! kinds.val[k]! k j →
      2*a.length-k ≤ bound) : b.val[j]!.val ≤ bound := by
  rcases ((h.2.2 rfl).2.2 j hj).2.2 with he | ⟨k,hk,hk',hu,he⟩
  · change b.val[j]!.val = a.val[j]!.val at he
    omega
  · change b.val[j]!.val = 2*a.length-k at he
    have := hall k hk hk' hu; omega

theorem reverse_unread_unchanged (a b : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs j : Nat) (h : reversePost a first active rows kinds inputs (true,b))
    (hj : j < a.length)
    (hall : ∀ k, inputs ≤ k → k < rows.length → ¬ reverseNeeded first active rows.val[k]! kinds.val[k]! k j) :
    b.val[j]!.val = a.val[j]!.val := by
  rcases ((h.2.2 rfl).2.2 j hj).2.2 with he | ⟨k,hk,hk',hu,he⟩
  · exact he
  · exact False.elim (hall k hk hk' hu)

theorem reverse_unique (a b c : LastUses) (first : Arrivals) (active : Flags) (rows : Rows)
    (kinds : Policies) (inputs j : Nat) (hb : reversePost a first active rows kinds inputs (true,b))
    (hc : reversePost a first active rows kinds inputs (true,c)) (hj : j < a.length) :
    b.val[j]!.val = c.val[j]!.val := by
  apply Nat.le_antisymm
  · exact reverse_least a b first active rows kinds inputs j _ hb hj
      (reverse_no_shorten a c first active rows kinds inputs j hc hj)
      (fun k hk hk' hu => reverse_operand_retained a c first active rows kinds inputs k j hc hk hk' hj hu)
  · exact reverse_least a c first active rows kinds inputs j _ hc hj
      (reverse_no_shorten a b first active rows kinds inputs j hb hj)
      (fun k hk hk' hu => reverse_operand_retained a b first active rows kinds inputs k j hb hk hk' hj hu)

end AxiomADResearch.NativeV4ReverseLifetimes
