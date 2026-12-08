import NativeV4SpanLoop

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4ArenaLoop
open native_guards AxiomADResearch.NativeV4Admission AxiomADResearch.NativeV4SpanLoop

-- Only used for total list access in specifications; every observed entry
-- index in the theorems below is strictly in bounds.
local instance : Inhabited LayoutEntry := ⟨⟨0#usize,0#usize,0#usize,0#usize,0#usize⟩⟩

abbrev Entries := Slice LayoutEntry

def inside (a : LayoutEntry) (j : Nat) : Prop :=
  a.offset.val ≤ j ∧ j < a.offset.val + a.len.val

/-- Independent global condition for entry k: valid bounds and lifetime,
    chronological starts, compatibility with initial state and every earlier
    span. In particular this does not mention the allocator or its checker. -/
def goodAt (original : Cells) (xs : Entries) (k : Nat) : Prop :=
  let a := xs.val[k]!
  0 < a.len.val ∧ a.offset.val + a.len.val ≤ original.length ∧ a.first.val ≤ a.last.val ∧
  (∀ p < k, xs.val[p]!.first.val ≤ a.first.val) ∧
  (∀ j, inside a j → reusable original.val[j]! a.first ∧
    ∀ p < k, inside xs.val[p]! j → xs.val[p]!.last.val < a.first.val)

def admitted (original : Cells) (xs : Entries) (n : Nat) : Prop :=
  ∀ k < n, goodAt original xs k

/-- Exact information retained in the last-expiration buffer: for any future
    event, the cell is reusable iff the initial cell and *every* processed
    allocation of that cell have expired. -/
def expirationSummary (original current : Cells) (xs : Entries) (n : Nat) : Prop :=
  ∀ j < original.length, ∀ f : Usize,
    reusable current.val[j]! f ↔ reusable original.val[j]! f ∧
      ∀ p < n, inside xs.val[p]! j → xs.val[p]!.last.val < f.val

def previousSpec (xs : Entries) (n : Nat) (prev : Usize) : Prop :=
  (∀ p < n, xs.val[p]!.first.val ≤ prev.val) ∧
  (n = 0 → prev.val = 0) ∧
  (0 < n → prev = xs.val[n-1]!.first)

def arenaPost (original : Cells) (xs : Entries) (r : ArenaValidation × Cells) : Prop :=
  r.2.length = original.length ∧
  (r.1 = .Valid ↔ admitted original xs xs.length) ∧
  (r.1 = .Valid → expirationSummary original r.2 xs xs.length)

theorem admitted_empty (original : Cells) (xs : Entries) : admitted original xs 0 := by
  intro k hk; omega

theorem summary_empty (original : Cells) (xs : Entries) : expirationSummary original original xs 0 := by
  intro j hj f
  simp

theorem previous_empty (xs : Entries) : previousSpec xs 0 0#usize := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp; omega
  · intro _; rfl
  · intro h; omega

theorem reusable_mono (o : Option Usize) (f g : Usize) (h : f.val ≤ g.val)
    (hr : reusable o f) : reusable o g := by
  cases o <;> simp_all [reusable]
  omega

theorem admitted_next (original : Cells) (xs : Entries) (n : Nat) :
    admitted original xs (n+1) ↔ admitted original xs n ∧ goodAt original xs n := by
  constructor
  · intro h; exact ⟨fun k hk => h k (by omega),h n (by omega)⟩
  · rintro ⟨h,hn⟩ k hk
    by_cases he : k = n
    · simpa [he] using hn
    · exact h k (by omega)

theorem previous_iff (xs : Entries) (n : Nat) (prev f : Usize)
    (h : previousSpec xs n prev) :
    prev.val ≤ f.val ↔ ∀ p < n, xs.val[p]!.first.val ≤ f.val := by
  constructor
  · intro hf p hp; exact Nat.le_trans (h.1 p hp) hf
  · intro hf
    by_cases hn : n = 0
    · rw [h.2.1 hn]; omega
    · rw [h.2.2 (by omega)]; exact hf (n-1) (by omega)

theorem previous_next (xs : Entries) (n : Nat) (prev : Usize)
    (hp : previousSpec xs n prev) (h : prev.val ≤ xs.val[n]!.first.val) :
    previousSpec xs (n+1) xs.val[n]!.first := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp'
    by_cases he : p = n
    · simp [he]
    · exact Nat.le_trans (hp.1 p (by omega)) h
  · intro h'; omega
  · intro _; simp

theorem local_ready_iff (original current : Cells) (xs : Entries) (n : Nat)
    (hs : expirationSummary original current xs n)
    (hb : xs.val[n]!.offset.val + xs.val[n]!.len.val ≤ original.length) :
    ready current xs.val[n]!.offset.val (xs.val[n]!.offset.val + xs.val[n]!.len.val)
      xs.val[n]!.first ↔
    ∀ j, inside xs.val[n]! j → reusable original.val[j]! xs.val[n]!.first ∧
      ∀ p < n, inside xs.val[p]! j → xs.val[p]!.last.val < xs.val[n]!.first.val := by
  constructor
  · intro h j hj
    exact (hs j (by have := hj.2; omega) _).mp (h j hj.1 hj.2)
  · intro h j hj hj'
    exact (hs j (by omega) _).mpr (h j ⟨hj,hj'⟩)

theorem summary_next (original current next : Cells) (xs : Entries) (n : Nat)
    (hs : expirationSummary original current xs n)
    (hlen : current.length = original.length)
    (hfl : xs.val[n]!.first.val ≤ xs.val[n]!.last.val)
    (hr : ready current xs.val[n]!.offset.val
      (xs.val[n]!.offset.val + xs.val[n]!.len.val) xs.val[n]!.first)
    (hupdate : spanPost current xs.val[n]!.offset.val
      (xs.val[n]!.offset.val + xs.val[n]!.len.val) xs.val[n]!.first xs.val[n]!.last (true,next)) :
    expirationSummary original next xs (n+1) := by
  intro j hj f
  by_cases h : inside xs.val[n]! j
  · have hn := hupdate.2.2.2 rfl j h.1 h.2
    change next.val[j]! = some xs.val[n]!.last at hn
    rw [hn]
    change xs.val[n]!.last.val < f.val ↔ _
    constructor
    · intro hf
      have hold := (hs j hj f).mp (reusable_mono _ _ _ (by omega) (hr j h.1 h.2))
      refine ⟨hold.1, ?_⟩
      intro p hp hjp
      by_cases he : p = n
      · simpa [he] using hf
      · exact hold.2 p (by omega) hjp
    · intro hf; exact hf.2 n (by omega) h
  · have hout : j < xs.val[n]!.offset.val ∨ xs.val[n]!.offset.val + xs.val[n]!.len.val ≤ j := by
      unfold inside at h; omega
    have hn := hupdate.2.2.1 j (by omega) hout
    change next.val[j]! = current.val[j]! at hn
    rw [hn, hs j hj f]
    constructor
    · rintro ⟨ho,hp⟩
      refine ⟨ho, ?_⟩
      intro p hpn hjp
      by_cases he : p = n
      · exact False.elim (h (he ▸ hjp))
      · exact hp p (by omega) hjp
    · rintro ⟨ho,hp⟩; exact ⟨ho,fun p hpn hjp => hp p (by omega) hjp⟩

private theorem layout_wp (capacity offset len : Usize) :
    layout_end capacity offset len ⦃ o =>
      match o with
      | some e => e.val = offset.val + len.val ∧ 0 < len.val ∧ e.val ≤ capacity.val
      | none => len.val = 0 ∨ capacity.val < offset.val + len.val ⦄ := by
  obtain ⟨o,ho,hs⟩ := layout_end_spec capacity offset len
  rw [ho]
  exact (WP.spec_ok _).mpr hs

/-- The actual extracted outer validator loop terminates, preserves the scratch
    length, and accepts precisely the independent global admission condition. -/
theorem validator_loop_spec (original current : Cells) (xs : Entries) (prev i : Usize)
    (hlen : current.length = original.length) (hi : i.val ≤ xs.length)
    (ha : admitted original xs i.val) (hp : previousSpec xs i.val prev)
    (hs : expirationSummary original current xs i.val) :
    validate_spans_loop current xs prev i ⦃ r => arenaPost original xs r ⦄ := by
  unfold validate_spans_loop
  apply loop.spec_decr_nat (fun p : Cells × Usize × Usize => xs.length - p.2.2.val)
    (fun p => p.1.length = original.length ∧ p.2.2.val ≤ xs.length ∧
      admitted original xs p.2.2.val ∧ previousSpec xs p.2.2.val p.2.1 ∧
      expirationSummary original p.1 xs p.2.2.val)
    _ _ _ ?_ ⟨hlen,hi,ha,hp,hs⟩
  rintro ⟨current,prev,i⟩ ⟨hlen,hi,ha,hp,hs⟩
  dsimp only at hlen hi ha hp hs ⊢
  unfold validate_spans_loop.body
  dsimp only
  split
  next h =>
    have hix : i.val < xs.length := by simpa using h
    apply WP.spec_bind (Slice.index_usize_spec xs i hix)
    intro a he
    have he' : a = xs.val[i.val]! := by rw [he, getElem!_pos xs.val i.val hix]
    clear he
    subst a
    apply WP.spec_bind (layout_wp (Slice.len current) xs.val[i.val]!.offset xs.val[i.val]!.len)
    intro o ho
    cases o with
    | none =>
      simp only [WP.spec_ok]
      refine ⟨hlen, ?_, by intro h; cases h⟩
      constructor
      · intro h; cases h
      · intro h
        obtain ⟨hpos,hcap,_⟩ := h i.val hix
        simp only [Slice.len_val,hlen] at ho
        rcases ho with h | h <;> omega
    | some e =>
      obtain ⟨he,hpos,hcap⟩ := ho
      simp only [Slice.len_val,hlen] at hcap
      dsimp only
      apply WP.spec_bind (lifetime_spec prev xs.val[i.val]!.first xs.val[i.val]!.last)
      intro b hb
      split
      next htrue =>
        have hl : prev.val ≤ xs.val[i.val]!.first.val ∧ xs.val[i.val]!.first.val ≤ xs.val[i.val]!.last.val :=
          of_decide_eq_true (hb.symm.trans htrue)
        apply WP.spec_bind (advance_span_spec current xs.val[i.val]!.offset e xs.val[i.val]!.first xs.val[i.val]!.last)
        rintro ⟨accepted,next⟩ hnext
        change (if accepted = true then
          (do let i3 ← i + 1#usize; ok (cont (next,xs.val[i.val]!.first,i3)))
          else ok (done (ArenaValidation.LiveOverlap,next))) ⦃ r => _ ⦄
        split
        next haccept =>
          have hready := ((hnext.2.1).mp haccept).2.2
          rw [he] at hready
          have hgood : goodAt original xs i.val := by
            exact ⟨hpos,by omega,hl.2,(previous_iff xs i.val prev _ hp).mp hl.1,
              (local_ready_iff original current xs i.val hs (by omega)).mp hready⟩
          have hnext' : spanPost current xs.val[i.val]!.offset.val
              (xs.val[i.val]!.offset.val + xs.val[i.val]!.len.val) xs.val[i.val]!.first xs.val[i.val]!.last (true,next) := by
            simpa only [he,haccept] using hnext
          have hsummary := summary_next original current next xs i.val hs hlen hl.2 hready hnext'
          have hmax : i.val + (1#usize).val ≤ Usize.max := by
            have := xs.property; scalar_tac
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hmax)
          intro i' hi'
          simp only [WP.spec_ok]
          have hin : i'.val = i.val + 1 := by simpa using hi'
          refine ⟨⟨hnext.1.trans hlen,by omega,?_,?_,?_⟩,by omega⟩
          · rw [hin, admitted_next]; exact ⟨ha,hgood⟩
          · rw [hin]; exact previous_next xs i.val prev hp hl.1
          · simpa only [hin] using hsummary
        next hrejected =>
          simp only [WP.spec_ok]
          refine ⟨hnext.1.trans hlen, ?_, by intro h; cases h⟩
          constructor
          · intro h; cases h
          · intro hall
            obtain ⟨_,_,_,_,hg⟩ := hall i.val hix
            have hready := (local_ready_iff original current xs i.val hs (by omega)).mpr hg
            exfalso
            apply hrejected
            apply hnext.2.1.mpr
            refine ⟨by omega,by omega,?_⟩
            simpa only [he] using hready
      next hfalse =>
        simp only [WP.spec_ok]
        refine ⟨hlen, ?_, by intro h; cases h⟩
        constructor
        · intro h; cases h
        · intro hall
          obtain ⟨_,_,hfl,hprev,_⟩ := hall i.val hix
          exfalso
          apply hfalse
          rw [hb]
          exact decide_eq_true ⟨(previous_iff xs i.val prev _ hp).mpr hprev,hfl⟩
  next h =>
    have hn : ¬ i.val < xs.length := by simpa using h
    have he : i.val = xs.length := by omega
    simp only [WP.spec_ok]
    refine ⟨hlen, ?_, ?_⟩
    · simp [← he, ha]
    · intro _; simpa only [← he] using hs

theorem validate_spans_spec (original : Cells) (xs : Entries) :
    validate_spans original xs ⦃ r => arenaPost original xs r ⦄ := by
  unfold validate_spans
  apply validator_loop_spec original original xs
  · rfl
  · simp
  · exact admitted_empty original xs
  · exact previous_empty xs
  · exact summary_empty original xs

end AxiomADResearch.NativeV4ArenaLoop
