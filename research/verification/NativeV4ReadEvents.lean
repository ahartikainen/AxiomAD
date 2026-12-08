import NativeV4Allocation

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4ReadEvents
open native_guards AxiomADResearch.NativeV4Allocation

abbrev LastUses := Slice Usize
abbrev Reads := Slice ReadEvent
local instance : Inhabited ReadEvent := ⟨⟨0#usize, 0#usize⟩⟩

/-- The actual read update is total, preserves other cells, and takes the
    exact maximum of the old inclusive expiration and the requested event. -/
def readPost (a : LastUses) (q : ReadEvent) (r : Bool × LastUses) : Prop :=
  r.2.length = a.length ∧ (r.1 = true ↔ q.register.val < a.length) ∧
  ∀ j < a.length, r.2.val[j]!.val =
    if j = q.register.val then max a.val[j]!.val q.event.val else a.val[j]!.val

theorem retain_read_spec (a : LastUses) (q : ReadEvent) :
    retain_read a q ⦃ r => readPost a q r ⦄ := by
  unfold retain_read
  dsimp only
  split
  next h =>
    have hb : a.length ≤ q.register.val := by simpa using h
    simp only [WP.spec_ok, readPost, Bool.false_eq_true, false_iff, true_and]
    refine ⟨by omega, ?_⟩
    intro j hj
    simp [show j ≠ q.register.val by omega]
  next h =>
    have hb : q.register.val < a.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec a q.register hb)
    intro x hx
    have hx' : x = a.val[q.register.val]! := by rw [hx, getElem!_pos a.val q.register.val hb]
    apply WP.spec_bind (retain_until_spec x q.event)
    intro v hv
    apply WP.spec_bind (Slice.update_spec a q.register v hb)
    intro b he
    subst b
    simp only [WP.spec_ok, readPost, Slice.set, Slice.setAtNat_length, hb, true_and]
    intro j hj
    rw [Slice.getElem!_Nat_setAtNat a q.register.val j v hb]
    by_cases h : j = q.register.val
    · simp [h, hv, hx']
    · simp [h]

/-- Pointwise least upper bound of all events in the processed prefix.
    The witness clause excludes artificial lifetime extension. -/
def exactPrefix (a b : LastUses) (reads : Reads) (i : Nat) : Prop :=
  b.length = a.length ∧
  (∀ k < i, reads.val[k]!.register.val < a.length) ∧
  ∀ j < a.length,
    a.val[j]!.val ≤ b.val[j]!.val ∧
    (∀ k < i, reads.val[k]!.register.val = j → reads.val[k]!.event.val ≤ b.val[j]!.val) ∧
    (b.val[j]!.val = a.val[j]!.val ∨
      ∃ k < i, reads.val[k]!.register.val = j ∧ b.val[j]!.val = reads.val[k]!.event.val)

def streamPost (a : LastUses) (reads : Reads) (r : Bool × LastUses) : Prop :=
  r.2.length = a.length ∧
  (r.1 = true ↔ ∀ k < reads.length, reads.val[k]!.register.val < a.length) ∧
  (r.1 = true → exactPrefix a r.2 reads reads.length)

theorem empty_prefix (a : LastUses) (reads : Reads) : exactPrefix a a reads 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk; omega
  · intro j hj
    exact ⟨Nat.le_refl _, fun k hk => False.elim (by omega), Or.inl rfl⟩

theorem extend_prefix (a b c : LastUses) (reads : Reads) (i : Nat)
    (hp : exactPrefix a b reads i) (h : readPost b reads.val[i]! (true,c)) :
    exactPrefix a c reads (i+1) := by
  obtain ⟨hb,hvalid,hp⟩ := hp
  obtain ⟨hc,hr,hcval⟩ := h
  have hreg := hr.mp rfl
  refine ⟨hc.trans hb, ?_, ?_⟩
  · intro k hk
    by_cases he : k = i
    · simpa [he,hb] using hreg
    · exact hvalid k (by omega)
  · intro j hj
    obtain ⟨hbase,hupper,hwit⟩ := hp j hj
    have hv := hcval j (by omega)
    dsimp only at hv
    by_cases he : j = reads.val[i]!.register.val
    · rw [ite_eq_left he] at hv
      refine ⟨by omega, ?_, ?_⟩
      · intro k hk hkj
        by_cases hki : k = i
        · subst k; omega
        · have hu := hupper k (by omega) hkj; omega
      · by_cases hm : b.val[j]!.val ≤ reads.val[i]!.event.val
        · exact Or.inr ⟨i,by omega,he.symm,by omega⟩
        · have hcb : c.val[j]!.val = b.val[j]!.val := by omega
          rw [hcb]
          rcases hwit with hw | ⟨k,hk,hkj,hw⟩
          · exact Or.inl hw
          · exact Or.inr ⟨k,by omega,hkj,hw⟩
    · rw [ite_eq_right he] at hv
      refine ⟨by omega, ?_, ?_⟩
      · intro k hk hkj
        have hne : k ≠ i := by intro hh; subst k; exact he hkj.symm
        have hu := hupper k (by omega) hkj
        omega
      · rw [hv]
        rcases hwit with hw | ⟨k,hk,hkj,hw⟩
        · exact Or.inl hw
        · exact Or.inr ⟨k,by omega,hkj,hw⟩

private theorem retain_loop_spec (a b : LastUses) (reads : Reads) (i : Usize)
    (hi : i.val ≤ reads.length) (hp : exactPrefix a b reads i.val) :
    retain_reads_loop b reads i ⦃ r => streamPost a reads r ⦄ := by
  unfold retain_reads_loop
  apply loop.spec_decr_nat (fun p : LastUses × Usize => reads.length - p.2.val)
    (fun p => p.2.val ≤ reads.length ∧ exactPrefix a p.1 reads p.2.val)
    _ _ _ ?_ ⟨hi,hp⟩
  rintro ⟨b,i⟩ ⟨hi,hp⟩
  dsimp only at hi hp ⊢
  unfold retain_reads_loop.body
  dsimp only
  split
  next h =>
    have hlt : i.val < reads.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec reads i hlt)
    intro q hq
    have hq' : q = reads.val[i.val]! := by rw [hq, getElem!_pos reads.val i.val hlt]
    clear hq
    subst q
    apply WP.spec_bind (retain_read_spec b reads.val[i.val]!)
    rintro ⟨valid,c⟩ hc
    change (if valid = true then (do let next ← i + 1#usize; ok (cont (c,next)))
      else ok (done (false,c))) ⦃ r => _ ⦄
    split
    next ht =>
      have hc' : readPost b reads.val[i.val]! (true,c) := by simpa only [ht] using hc
      have hm : i.val + (1#usize).val ≤ Usize.max := by have := reads.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
      intro next hn
      have hnext : next.val = i.val + 1 := by simpa using hn
      simp only [WP.spec_ok]
      exact ⟨⟨by omega,by simpa only [hnext] using extend_prefix a b c reads i.val hp hc'⟩,by omega⟩
    next hf =>
      simp only [WP.spec_ok]
      refine ⟨hc.1.trans hp.1, ?_, by intro h; cases h⟩
      constructor
      · intro h; cases h
      · intro hall
        have hb := hall i.val hlt
        exact False.elim (hf (hc.2.1.mpr (by simpa [hp.1] using hb)))
  next h =>
    have hn : ¬ i.val < reads.length := by simpa using h
    have he : i.val = reads.length := by omega
    simp only [WP.spec_ok,streamPost,true_iff,true_implies]
    rw [← he]
    exact ⟨hp.1,hp.2.1,hp⟩

theorem retain_reads_spec (a : LastUses) (reads : Reads) :
    retain_reads a reads ⦃ r => streamPost a reads r ⦄ := by
  unfold retain_reads
  apply retain_loop_spec
  · simp
  · simpa using empty_prefix a reads

/-- Every read lies inside the retained inclusive lifetime. -/
theorem admitted_read_retained (a b : LastUses) (reads : Reads)
    (h : streamPost a reads (true,b)) (k : Nat) (hk : k < reads.length) :
    reads.val[k]!.event.val ≤ b.val[reads.val[k]!.register.val]!.val := by
  have hp := h.2.2 rfl
  have hb := hp.2.1 k hk
  exact (hp.2.2 _ hb).2.1 k hk rfl

/-- The result is the least possible safe last-use assignment, not only
    a conservative overestimate. -/
theorem admitted_least (a b : LastUses) (reads : Reads)
    (h : streamPost a reads (true,b)) (j bound : Nat) (hj : j < a.length)
    (hbase : a.val[j]!.val ≤ bound)
    (hall : ∀ k < reads.length, reads.val[k]!.register.val = j → reads.val[k]!.event.val ≤ bound) :
    b.val[j]!.val ≤ bound := by
  rcases ((h.2.2 rfl).2.2 j hj).2.2 with he | ⟨k,hk,hkj,he⟩
  · change b.val[j]!.val = a.val[j]!.val at he
    omega
  · change b.val[j]!.val = reads.val[k]!.event.val at he
    have := hall k hk hkj; omega

theorem admitted_no_shorten (a b : LastUses) (reads : Reads)
    (h : streamPost a reads (true,b)) (j : Nat) (hj : j < a.length) :
    a.val[j]!.val ≤ b.val[j]!.val := (h.2.2 rfl).2.2 j hj |>.1

theorem reject_invalid_read (a b : LastUses) (reads : Reads) (valid : Bool)
    (h : streamPost a reads (valid,b)) (k : Nat) (hk : k < reads.length)
    (hb : a.length ≤ reads.val[k]!.register.val) : valid = false := by
  cases valid with
  | false => rfl
  | true => have := h.2.1.mp rfl k hk; omega


/-- The runtime applies bounded per-instruction batches, not a graph-sized
    edge allocation. Each successful batch is an actual extracted contract. -/
inductive RetentionChain : LastUses → List Reads → LastUses → Prop where
  | nil (a : LastUses) : RetentionChain a [] a
  | cons {a b c : LastUses} {reads : Reads} {rest : List Reads} :
      streamPost a reads (true,b) → RetentionChain b rest c → RetentionChain a (reads :: rest) c

theorem chain_length (a b : LastUses) (batches : List Reads) (h : RetentionChain a batches b) :
    b.length = a.length := by
  induction h with
  | nil => rfl
  | cons hs _ ih => exact ih.trans hs.1

theorem chain_no_shorten (a b : LastUses) (batches : List Reads) (h : RetentionChain a batches b)
    (j : Nat) (hj : j < a.length) : a.val[j]!.val ≤ b.val[j]!.val := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons a mid b reads rest hs hc ih =>
    have hl : mid.length = a.length := hs.1
    exact Nat.le_trans (admitted_no_shorten a mid reads hs j hj) (ih (by omega))

theorem chain_read_retained (a b : LastUses) (batches : List Reads) (h : RetentionChain a batches b)
    (reads : Reads) (hm : reads ∈ batches) (k : Nat) (hk : k < reads.length) :
    reads.val[k]!.register.val < a.length ∧ reads.val[k]!.event.val ≤ b.val[reads.val[k]!.register.val]!.val := by
  induction h with
  | nil => simp at hm
  | @cons a mid b head rest hs hc ih =>
    have hl : mid.length = a.length := hs.1
    rcases List.mem_cons.mp hm with he | hr
    · subst reads
      have hb := hs.2.1.mp rfl k hk
      have hv := admitted_read_retained a mid head hs k hk
      exact ⟨hb,Nat.le_trans hv (chain_no_shorten mid b rest hc _ (by omega))⟩
    · obtain ⟨hb,hv⟩ := ih hr
      exact ⟨by omega,hv⟩

theorem chain_least (a b : LastUses) (batches : List Reads) (h : RetentionChain a batches b)
    (j bound : Nat) (hj : j < a.length) (hbase : a.val[j]!.val ≤ bound)
    (hall : ∀ reads ∈ batches, ∀ k < reads.length,
      reads.val[k]!.register.val = j → reads.val[k]!.event.val ≤ bound) : b.val[j]!.val ≤ bound := by
  induction h with
  | nil => exact hbase
  | @cons a mid b reads rest hs hc ih =>
    have hl : mid.length = a.length := hs.1
    have hv := admitted_least a mid reads hs j bound hj hbase (hall reads (by simp))
    exact ih (by omega) hv (fun q hq => hall q (by simp [hq]))

end AxiomADResearch.NativeV4ReadEvents
