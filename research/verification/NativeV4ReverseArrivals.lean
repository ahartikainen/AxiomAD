import NativeV4ForwardLifetimes

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4ReverseArrivals
open native_guards AxiomADResearch.NativeV4Admission AxiomADResearch.NativeV4GraphActivity
open AxiomADResearch.NativeV4ActivityEvents AxiomADResearch.NativeV4ForwardLifetimes

abbrev Arrivals := Slice (Option Usize)
local instance : Inhabited ActivityRow := ⟨⟨none,none⟩⟩

def value (o : Option Usize) : Option Nat := o.map (fun x => x.val)

def meet (o : Option Nat) (e : Nat) : Option Nat :=
  match o with
  | none => some e
  | some v => some (min v e)

def hit (active : Flags) (operand : Option Usize) (j : Nat) : Prop :=
  names operand j ∧ active.val[j]! = true

local instance (a : Option Usize) (j : Nat) : Decidable (names a j) := by cases a <;> unfold names <;> infer_instance
local instance (row : ActivityRow) (j : Nat) : Decidable (readsRegister row j) := by unfold readsRegister; infer_instance
local instance (active : Flags) (a : Option Usize) (j : Nat) : Decidable (hit active a j) := by unfold hit; infer_instance

private theorem meet_idem (a : Option Nat) (e : Nat) : meet (meet a e) e = meet a e := by
  cases a <;> simp [meet]

private theorem arrival_value (a : Option Usize) (e v : Usize) (h : v.val = arrival a e) :
    value (some v) = meet (value a) e.val := by
  cases a <;> simp_all [value,meet,arrival]

def markPost (first : Arrivals) (active : Flags) (operand : Option Usize) (event : Nat)
    (out : Bool × Arrivals) : Prop :=
  out.2.length = first.length ∧
  (out.1 = true ↔ before first.length operand ∧ before active.length operand) ∧
  ∀ j < first.length, value out.2.val[j]! =
    if out.1 = true ∧ hit active operand j then meet (value first.val[j]!) event else value first.val[j]!

theorem mark_arrival_spec (first : Arrivals) (active : Flags) (operand : Option Usize) (e : Usize) :
    mark_arrival first active operand e ⦃ r => markPost first active operand e.val r ⦄ := by
  cases operand with
  | none => simp [mark_arrival,markPost,before,hit,names]
  | some a =>
    unfold mark_arrival
    dsimp only
    split
    next h =>
      have hb : first.length ≤ a.val := by simpa using h
      simp [markPost,before,show ¬ a.val < first.length by omega]
    next h =>
      have hb : a.val < first.length := by simpa using h
      split
      next h =>
        have ha : active.length ≤ a.val := by simpa using h
        simp [markPost,before,show ¬ a.val < active.length by omega]
      next h =>
        have ha : a.val < active.length := by simpa using h
        apply WP.spec_bind (Slice.index_usize_spec active a ha)
        intro b hb'
        have hbit : b = active.val[a.val]! := by rw [hb',getElem!_pos active.val a.val ha]
        split
        next ht =>
          apply WP.spec_bind (Slice.index_usize_spec first a hb)
          intro old hold
          have ho : old = first.val[a.val]! := by rw [hold,getElem!_pos first.val a.val hb]
          apply WP.spec_bind (first_arrival_spec old e)
          intro v hv
          apply WP.spec_bind (Slice.update_spec first a (some v) hb)
          intro out hout
          subst out
          apply (WP.spec_ok _).mpr
          refine ⟨by simp [Slice.set,Slice.setAtNat_length], ⟨fun _ => ⟨hb,ha⟩,fun _ => rfl⟩,?_⟩
          intro j hj
          change value (Slice.setAtNat first a.val (some v)).val[j]! = _
          rw [Slice.getElem!_Nat_setAtNat first a.val j (some v) hb]
          by_cases hj' : j = a.val
          · subst j
            simp [hit,names,← hbit,ht,arrival_value _ _ _ hv,ho]
          · simp [hit,names,hj']
        next hf =>
          apply (WP.spec_ok _).mpr
          refine ⟨rfl,⟨fun _ => ⟨hb,ha⟩,fun _ => rfl⟩,?_⟩
          intro j hj
          by_cases hj' : j = a.val
          · subst j
            simp [hit,names,← hbit,hf]
          · simp [hit,names,hj']

-- Reachability is encoded by a present arrival, not a numeric sentinel.
def reached (first : Arrivals) (r : Nat) : Prop := first.val[r]! ≠ none
local instance (first : Arrivals) (r : Nat) : Decidable (reached first r) := by unfold reached; infer_instance

def edge (active : Flags) (row : ActivityRow) (j : Nat) : Prop :=
  active.val[j]! = true ∧ readsRegister row j
local instance (active : Flags) (row : ActivityRow) (j : Nat) : Decidable (edge active row j) := by unfold edge; infer_instance

def stepPost (first : Arrivals) (active : Flags) (row : ActivityRow) (r e : Nat)
    (out : Bool × Arrivals) : Prop :=
  out.2.length = first.length ∧
  (out.1 = true ↔ first.length = active.length ∧ r < first.length ∧ rowBefore r row) ∧
  (out.1 = true → ∀ j < first.length, value out.2.val[j]! =
    if reached first r ∧ edge active row j then meet (value first.val[j]!) e else value first.val[j]!)

private theorem failed_step (first : Arrivals) (active : Flags) (row : ActivityRow) (r e : Nat)
    (h : ¬ (first.length = active.length ∧ r < first.length ∧ rowBefore r row)) :
    stepPost first active row r e (false,first) := by simp [stepPost,h]

theorem reverse_arrival_step_spec (first : Arrivals) (active : Flags) (row : ActivityRow) (r e : Usize) :
    reverse_arrival_step first active row r e ⦃ out => stepPost first active row r.val e.val out ⦄ := by
  unfold reverse_arrival_step
  dsimp only
  split
  next h =>
    have hb : first.length ≠ active.length := by simpa using h
    exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ (by simp [hb]))
  next h =>
    have hl : first.length = active.length := by simpa using h
    split
    next h =>
      have hb : first.length ≤ r.val := by simpa using h
      exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ (by omega))
    next h =>
      have hb : r.val < first.length := by simpa using h
      apply WP.spec_bind (prior_optional_spec r row.a)
      intro b hba
      split
      next ha =>
        have ha' := hba.mp ha
        apply WP.spec_bind (prior_optional_spec r row.b)
        intro b hbb
        split
        next hc =>
          have hrow : rowBefore r.val row := ⟨ha',hbb.mp hc⟩
          apply WP.spec_bind (Slice.index_usize_spec first r hb)
          intro old ho
          have ho' : old = first.val[r.val]! := by rw [ho,getElem!_pos first.val r.val hb]
          cases old with
          | none =>
            have hn : ¬ reached first r.val := by unfold reached; rw [← ho']; simp
            exact (WP.spec_ok _).mpr ⟨rfl,⟨fun _ => ⟨hl,hb,hrow⟩,fun _ => rfl⟩,by intro _ j _; simp [hn]⟩
          | some v =>
            have hreach : reached first r.val := by unfold reached; rw [← ho']; simp
            dsimp only
            apply WP.spec_bind (mark_arrival_spec first active row.a e)
            rintro ⟨okA,middle⟩ hm
            have hma : okA = true := hm.2.1.mpr ⟨before_mono row.a r.val first.length (by omega) hrow.1,before_mono row.a r.val active.length (by omega) hrow.1⟩
            change (if okA = true then mark_arrival middle active row.b e else ok (false,middle)) ⦃ out => _ ⦄
            rw [ite_eq_left hma]
            apply WP.spec_mono (mark_arrival_spec middle active row.b e)
            intro out hout
            have hlen : middle.length = first.length := hm.1
            have hmb : out.1 = true := hout.2.1.mpr ⟨before_mono row.b r.val middle.length (by omega) hrow.2,before_mono row.b r.val active.length (by omega) hrow.2⟩
            refine ⟨hout.1.trans hlen,⟨fun _ => ⟨hl,hb,hrow⟩,fun _ => hmb⟩,?_⟩
            intro _ j hj
            have h1 := hm.2.2 j hj
            have h2 := hout.2.2 j (by omega)
            change value middle.val[j]! = _ at h1
            rw [h2,h1]
            by_cases hA : names row.a j <;> by_cases hB : names row.b j <;> by_cases hactive : active.val[j]! = true <;>
              simp [hma,hmb,hreach,hit,edge,readsRegister,hA,hB,hactive,meet_idem]
        next hc => exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ (fun h => hc (hbb.mpr h.2.2.2)))
      next ha => exact (WP.spec_ok _).mpr (failed_step _ _ _ _ _ (fun h => ha (hba.mpr h.2.2.1)))

def atPost (first : Arrivals) (active : Flags) (row : ActivityRow) (n r : Nat)
    (out : Bool × Arrivals) : Prop :=
  out.2.length = first.length ∧
  (out.1 = true ↔ n ≤ 1000000 ∧ r < n ∧ first.length = active.length ∧ r < first.length ∧ rowBefore r row) ∧
  (out.1 = true → ∀ j < first.length, value out.2.val[j]! =
    if reached first r ∧ edge active row j then meet (value first.val[j]!) (2*n-r) else value first.val[j]!)

theorem reverse_arrival_at_spec (first : Arrivals) (active : Flags) (row : ActivityRow) (n r : Usize) :
    reverse_arrival_at first active row n r ⦃ out => atPost first active row n.val r.val out ⦄ := by
  unfold reverse_arrival_at
  apply WP.spec_bind (reverse_event_spec n r)
  intro o ho
  cases o with
  | none =>
    dsimp only at ho ⊢
    simp only [WP.spec_ok,atPost,Bool.false_eq_true,false_iff,false_implies,true_and]
    refine ⟨?_, trivial⟩
    intro h
    rcases ho with hbad | hbad <;> omega
  | some e =>
    dsimp only at ho ⊢
    apply WP.spec_mono (reverse_arrival_step_spec first active row r e)
    intro out hs
    simp only [atPost,ho.1,ho.2.1,true_and,← ho.2.2]
    exact hs

/-- A present arrival is exactly the least element of a nonempty candidate set. -/
def minimumOf (p : Nat → Prop) (v : Option Nat) : Prop :=
  match v with
  | none => ∀ e, ¬ p e
  | some a => p a ∧ ∀ e, p e → a ≤ e

theorem minimum_insert (p : Nat → Prop) (v : Option Nat) (e : Nat)
    (h : minimumOf p v) : minimumOf (fun a => p a ∨ a = e) (meet v e) := by
  cases v with
  | none =>
    refine ⟨Or.inr rfl,?_⟩
    intro a ha
    rcases ha with hp | he
    · exact False.elim (h a hp)
    · omega
  | some v =>
    obtain ⟨hv,hle⟩ := h
    change (p (min v e) ∨ min v e = e) ∧ _
    refine ⟨?_,?_⟩
    · by_cases h : v ≤ e
      · exact Or.inl (by simpa [Nat.min_eq_left h] using hv)
      · exact Or.inr (Nat.min_eq_right (by omega))
    · intro a ha
      rcases ha with hp | he
      · have := hle a hp; omega
      · omega

theorem minimum_congr (p q : Nat → Prop) (v : Option Nat)
    (h : ∀ e, p e ↔ q e) (hp : minimumOf p v) : minimumOf q v := by
  cases v with
  | none => exact fun e he => hp e ((h e).mpr he)
  | some a => exact ⟨(h a).mp hp.1,fun e he => hp.2 e ((h e).mpr he)⟩

theorem minimum_unique (p : Nat → Prop) (a b : Option Nat)
    (ha : minimumOf p a) (hb : minimumOf p b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (ha _ hb.1)
  · exact False.elim (hb _ ha.1)
  · congr 1
    exact Nat.le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)

theorem reached_value (first : Arrivals) (j : Nat) :
    reached first j ↔ value first.val[j]! ≠ none := by
  unfold reached value
  cases first.val[j]! <;> simp

theorem edge_prior (active : Flags) (row : ActivityRow) (r j : Nat)
    (h : rowBefore r row) (he : edge active row j) : j < r := by
  rcases he.2 with ha | hb
  · have hh := h.1
    cases hopt : row.a <;> simp [names,before,hopt] at ha hh; omega
  · have hh := h.2
    cases hopt : row.b <;> simp [names,before,hopt] at hb hh; omega

/-- Candidates for register j are the supplied seeds and the contributions
    of reached successors in the processed suffix, with their actual reverse
    schedule events. This specification has no Rust loop or generated body. -/
def candidate (original current : Arrivals) (active : Flags) (rows : Rows)
    (i j event : Nat) : Prop :=
  value original.val[j]! = some event ∨
    ∃ k, i ≤ k ∧ k < rows.length ∧ reached current k ∧
      edge active rows.val[k]! j ∧ event = 2*rows.length-k

def arrivalSuffix (original current : Arrivals) (active : Flags) (rows : Rows) (i : Nat) : Prop :=
  current.length = original.length ∧
  (∀ k, i ≤ k → k < rows.length → rowBefore k rows.val[k]!) ∧
  ∀ j < original.length, minimumOf (candidate original current active rows i j) (value current.val[j]!)

theorem suffix_initial (original : Arrivals) (active : Flags) (rows : Rows) :
    arrivalSuffix original original active rows rows.length := by
  refine ⟨rfl,?_,?_⟩
  · intro k hk hk'; omega
  · intro j hj
    cases hv : value original.val[j]! with
    | none =>
      intro e he
      rcases he with h | ⟨k,hk,hk',_⟩
      · rw [hv] at h; contradiction
      · omega
    | some a =>
      refine ⟨Or.inl hv,?_⟩
      intro e he
      rcases he with h | ⟨k,hk,hk',_⟩
      · rw [hv] at h; simp at h; omega
      · omega

private theorem suffix_candidate (original current next : Arrivals) (active : Flags) (rows : Rows)
    (r j e : Nat) (hr : r < rows.length)
    (hkeep : ∀ k, r ≤ k → k < rows.length → (reached next k ↔ reached current k)) :
    candidate original next active rows r j e ↔
    candidate original current active rows (r+1) j e ∨
      (reached current r ∧ edge active rows.val[r]! j ∧ e = 2*rows.length-r) := by
  constructor
  · intro h
    rcases h with h | ⟨k,hk,hk',hreach,he,hev⟩
    · exact Or.inl (Or.inl h)
    · by_cases hk'': k = r
      · subst k
        exact Or.inr ⟨(hkeep r (by omega) hr).mp hreach,he,hev⟩
      · exact Or.inl (Or.inr ⟨k,by omega,hk',(hkeep k hk hk').mp hreach,he,hev⟩)
  · intro h
    rcases h with (h | ⟨k,hk,hk',hreach,he,hev⟩) | ⟨hreach,he,hev⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,by omega,hk',(hkeep k (by omega) hk').mpr hreach,he,hev⟩
    · exact Or.inr ⟨r,by omega,hr,(hkeep r (by omega) hr).mpr hreach,he,hev⟩

theorem suffix_extend (original current next : Arrivals) (active : Flags) (rows : Rows) (r : Nat)
    (hlen : rows.length = original.length) (hr : r < rows.length)
    (hp : arrivalSuffix original current active rows (r+1))
    (hs : atPost current active rows.val[r]! rows.length r (true,next)) :
    arrivalSuffix original next active rows r := by
  obtain ⟨hc,hprior,hmin⟩ := hp
  obtain ⟨hn,hvalid,hstep⟩ := hs
  have hrow := (hvalid.mp rfl).2.2.2.2
  have hstep := hstep rfl
  have hkeep : ∀ k, r ≤ k → k < rows.length → (reached next k ↔ reached current k) := by
    intro k hk hk'
    have he : ¬ edge active rows.val[r]! k := by intro he; have := edge_prior active rows.val[r]! r k hrow he; omega
    have hv := hstep k (by omega)
    rw [reached_value,reached_value]
    have hn : ¬ (reached current r ∧ edge active rows.val[r]! k) := fun h => he h.2
    change value next.val[k]! = _ at hv
    rw [ite_eq_right hn] at hv
    rw [hv]
  refine ⟨hn.trans hc,?_,?_⟩
  · intro k hk hk'
    by_cases h : k = r
    · simpa [h] using hrow
    · exact hprior k (by omega) hk'
  · intro j hj
    have hv := hstep j (by omega)
    change value next.val[j]! = _ at hv
    rw [hv]
    have hcand := fun e => suffix_candidate original current next active rows r j e hr hkeep
    by_cases he : reached current r ∧ edge active rows.val[r]! j
    · rw [ite_eq_left he]
      apply minimum_congr _ _ _ (fun e => ?_) (minimum_insert _ _ _ (hmin j hj))
      constructor
      · intro h
        exact (hcand e).mpr (h.elim Or.inl (fun h => Or.inr ⟨he.1,he.2,h⟩))
      · intro h
        rcases (hcand e).mp h with h | h
        · exact Or.inl h
        · exact Or.inr h.2.2
    · rw [ite_eq_right he]
      apply minimum_congr _ _ _ (fun e => ?_) (hmin j hj)
      constructor
      · intro h; exact (hcand e).mpr (Or.inl h)
      · intro h
        rcases (hcand e).mp h with h | h
        · exact h
        · exact False.elim (he ⟨h.1,h.2.1⟩)

def graphPost (original : Arrivals) (active : Flags) (rows : Rows) (inputs : Nat)
    (out : Bool × Arrivals) : Prop :=
  out.2.length = original.length ∧
  (out.1 = true ↔ rows.length = original.length ∧ active.length = original.length ∧
    inputs ≤ rows.length ∧ rows.length ≤ 1000000 ∧
    ∀ k, inputs ≤ k → k < rows.length → rowBefore k rows.val[k]!) ∧
  (out.1 = true → arrivalSuffix original out.2 active rows inputs)

private theorem reverse_loop_spec (original current : Arrivals) (active : Flags) (rows : Rows)
    (inputs n i : Usize) (hlen : n.val = rows.length) (ho : rows.length = original.length)
    (ha : active.length = original.length) (hcap : n.val ≤ 1000000)
    (hi : inputs.val ≤ i.val) (hb : i.val ≤ rows.length)
    (hp : arrivalSuffix original current active rows i.val) :
    reverse_arrivals_loop current active rows inputs n i ⦃ r => graphPost original active rows inputs.val r ⦄ := by
  unfold reverse_arrivals_loop
  apply loop.spec_decr_nat (fun p : Arrivals × Usize => p.2.val)
    (fun p => inputs.val ≤ p.2.val ∧ p.2.val ≤ rows.length ∧ arrivalSuffix original p.1 active rows p.2.val)
    _ _ _ ?_ ⟨hi,hb,hp⟩
  rintro ⟨current,i⟩ ⟨hi,hb,hp⟩
  dsimp only at hi hb hp ⊢
  unfold reverse_arrivals_loop.body
  split
  next h =>
    have hlt : inputs.val < i.val := h
    apply WP.spec_bind (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    intro k hk
    have hk' : k.val+1 = i.val := by scalar_tac
    have hbound : k.val < rows.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec rows k hbound)
    intro row hrow
    have hr : row = rows.val[k.val]! := by rw [hrow,getElem!_pos rows.val k.val hbound]
    clear hrow
    subst row
    apply WP.spec_bind (reverse_arrival_at_spec current active rows.val[k.val]! n k)
    rintro ⟨valid,next⟩ hs
    change (if valid = true then ok (cont (next,k)) else ok (done (false,next))) ⦃ r => _ ⦄
    split
    next ht =>
      have hs' : atPost current active rows.val[k.val]! rows.length k.val (true,next) := by simpa [ht,hlen] using hs
      simp only [WP.spec_ok]
      exact ⟨⟨by omega,by omega,suffix_extend original current next active rows k.val ho hbound (by simpa [hk'] using hp) hs'⟩,by omega⟩
    next hf =>
      simp only [WP.spec_ok]
      refine ⟨hs.1.trans hp.1,?_,by intro h; cases h⟩
      constructor
      · intro h; cases h
      · intro hall
        have hv : valid = true := hs.2.1.mpr ⟨hcap,by omega,by have := hp.1; omega,by have := hp.1; omega,hall.2.2.2.2 k.val (by omega) hbound⟩
        exact False.elim (hf hv)
  next h =>
    have hh : ¬ inputs.val < i.val := h
    have he : i.val = inputs.val := by omega
    simp only [WP.spec_ok,graphPost,true_iff,true_implies]
    rw [he] at hp
    exact ⟨hp.1,⟨ho,ha,by omega,by omega,hp.2.1⟩,hp⟩

private theorem graph_failed (original : Arrivals) (active : Flags) (rows : Rows) (inputs : Nat)
    (h : ¬ (rows.length = original.length ∧ active.length = original.length ∧ inputs ≤ rows.length ∧ rows.length ≤ 1000000)) :
    graphPost original active rows inputs (false,original) := by
  refine ⟨rfl,?_,by intro h; cases h⟩
  constructor
  · intro h; cases h
  · intro hs
    exact False.elim (h ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩)

theorem reverse_arrivals_spec (original : Arrivals) (active : Flags) (rows : Rows) (inputs : Usize) :
    reverse_arrivals original active rows inputs ⦃ r => graphPost original active rows inputs.val r ⦄ := by
  unfold reverse_arrivals
  dsimp only
  split
  next h =>
    have hh : original.length ≠ rows.length := by simpa using h
    exact (WP.spec_ok _).mpr (graph_failed _ _ _ _ (by omega))
  next h =>
    have ho : rows.length = original.length := (show original.length = rows.length from by simpa using h).symm
    split
    next h =>
      have hh : active.length ≠ rows.length := by simpa using h
      exact (WP.spec_ok _).mpr (graph_failed _ _ _ _ (by omega))
    next h =>
      have hh : active.length = rows.length := by simpa using h
      have ha : active.length = original.length := hh.trans ho
      split
      next h =>
        have hh : rows.length < inputs.val := by simpa using h
        exact (WP.spec_ok _).mpr (graph_failed _ _ _ _ (by omega))
      next h =>
        have hi : inputs.val ≤ rows.length := by simpa using h
        split
        next h =>
          have hh : 1000000 < rows.length := by simpa [LIMIT] using h
          exact (WP.spec_ok _).mpr (graph_failed _ _ _ _ (by omega))
        next h =>
          have hc : rows.length ≤ 1000000 := by simpa [LIMIT] using h
          exact reverse_loop_spec original original active rows inputs (Slice.len rows) (Slice.len rows) (by simp) ho ha (by simpa using hc) (by simpa using hi) (by simp) (by simpa using suffix_initial original active rows)

/-- The nonempty candidate set criterion is exact, with no numerical sentinel. -/
theorem reached_iff_candidate (original current : Arrivals) (active : Flags) (rows : Rows)
    (i j : Nat) (hs : arrivalSuffix original current active rows i) (hj : j < original.length) :
    reached current j ↔ ∃ e, candidate original current active rows i j e := by
  have hm := hs.2.2 j hj
  rw [reached_value]
  cases hv : value current.val[j]! with
  | none =>
    rw [hv] at hm
    constructor
    · intro h; exact False.elim (h rfl)
    · rintro ⟨e,he⟩; exact False.elim (hm e he)
  | some e =>
    rw [hv] at hm
    exact ⟨fun _ => ⟨e,hm.1⟩,fun _ => by simp⟩

/-- On admitted rows, reachability is precisely a seed or an active edge
    from a strictly later reached operation. -/
theorem reverse_reachable_iff (original current : Arrivals) (active : Flags) (rows : Rows)
    (inputs j : Nat) (h : graphPost original active rows inputs (true,current)) (hj : j < original.length) :
    reached current j ↔ reached original j ∨
      ∃ k, inputs ≤ k ∧ j < k ∧ k < rows.length ∧ reached current k ∧ edge active rows.val[k]! j := by
  have hs := h.2.2 rfl
  rw [reached_iff_candidate original current active rows inputs j hs hj]
  constructor
  · rintro ⟨e,he⟩
    rcases he with hseed | ⟨k,hk,hkn,hr,hedge,_⟩
    · exact Or.inl ((reached_value original j).mpr (by rw [hseed]; simp))
    · exact Or.inr ⟨k,hk,edge_prior active rows.val[k]! k j (hs.2.1 k hk hkn) hedge,hkn,hr,hedge⟩
  · intro hreach
    rcases hreach with hseed | ⟨k,hk,_,hkn,hr,hedge⟩
    · have hseed' := (reached_value original j).mp hseed
      cases hv : value original.val[j]! with
      | none => exact False.elim (hseed' hv)
      | some e => exact ⟨e,Or.inl hv⟩
    · exact ⟨2*rows.length-k,Or.inr ⟨k,hk,hkn,hr,hedge,rfl⟩⟩

theorem reverse_candidate_arrives (original current : Arrivals) (active : Flags) (rows : Rows)
    (inputs j e : Nat) (h : graphPost original active rows inputs (true,current)) (hj : j < original.length)
    (he : candidate original current active rows inputs j e) :
    ∃ a, value current.val[j]! = some a ∧ a ≤ e := by
  have hm := (h.2.2 rfl).2.2 j hj
  cases hv : value current.val[j]! with
  | none => rw [hv] at hm; exact False.elim (hm e he)
  | some a => rw [hv] at hm; exact ⟨a,rfl,hm.2 e he⟩

theorem reverse_edge_arrives (original current : Arrivals) (active : Flags) (rows : Rows)
    (inputs j k : Nat) (h : graphPost original active rows inputs (true,current)) (hj : j < original.length)
    (hk : inputs ≤ k) (hkn : k < rows.length) (hr : reached current k) (he : edge active rows.val[k]! j) :
    ∃ a, value current.val[j]! = some a ∧ a ≤ 2*rows.length-k :=
  reverse_candidate_arrives original current active rows inputs j _ h hj (Or.inr ⟨k,hk,hkn,hr,he,rfl⟩)

theorem reverse_seed_arrives (original current : Arrivals) (active : Flags) (rows : Rows)
    (inputs j e : Nat) (h : graphPost original active rows inputs (true,current)) (hj : j < original.length)
    (he : value original.val[j]! = some e) : ∃ a, value current.val[j]! = some a ∧ a ≤ e :=
  reverse_candidate_arrives original current active rows inputs j e h hj (Or.inl he)

theorem reverse_inactive_unseeded (original current : Arrivals) (active : Flags) (rows : Rows)
    (inputs j : Nat) (h : graphPost original active rows inputs (true,current)) (hj : j < original.length)
    (hseed : ¬ reached original j) (hinactive : active.val[j]! = false) : ¬ reached current j := by
  intro hr
  rcases (reverse_reachable_iff original current active rows inputs j h hj).mp hr with h | ⟨k,_,_,_,_,he⟩
  · exact hseed h
  · have := he.1; simp [hinactive] at this

/-- Every reached noninput's first arrival precedes its own reverse event,
    when the supplied seeds are no later than the forward/output event. -/
theorem arrival_before_reverse (original current : Arrivals) (active : Flags) (rows : Rows)
    (inputs j a : Nat) (h : graphPost original active rows inputs (true,current)) (hj : j < original.length)
    (_hi : inputs ≤ j) (hv : value current.val[j]! = some a)
    (hseed : ∀ e, value original.val[j]! = some e → e ≤ rows.length) : a < 2*rows.length-j := by
  have hs := h.2.2 rfl
  have hn := (h.2.1.mp rfl).1
  have hm := hs.2.2 j hj
  rw [hv] at hm
  rcases hm.1 with h0 | ⟨k,hk,hkn,_,he,hv'⟩
  · have := hseed a h0; omega
  · have := edge_prior active rows.val[k]! k j (hs.2.1 k hk hkn) he
    omega

/-- With an initially absent cell, an active seed is exactly the seed event. -/
theorem active_seed_exact (first out : Arrivals) (active : Flags) (r : Usize) (e : Nat)
    (h : markPost first active (some r) e (true,out)) (habs : value first.val[r.val]! = none)
    (ha : active.val[r.val]! = true) : value out.val[r.val]! = some e := by
  have hr : r.val < first.length := (h.2.1.mp rfl).1
  have hv := h.2.2 r.val hr
  change value out.val[r.val]! = _ at hv
  rw [hv]
  have hh : (true,out).1 = true ∧ hit active (some r) r.val := ⟨rfl,⟨rfl,ha⟩⟩
  rw [ite_eq_left hh,habs]
  rfl

end AxiomADResearch.NativeV4ReverseArrivals
