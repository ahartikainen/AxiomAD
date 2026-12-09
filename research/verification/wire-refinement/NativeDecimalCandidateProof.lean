import CandidateDecimalBytes

namespace AxiomADResearch.NativeDecimalCandidateProof
open Aeneas Aeneas.Std Result ControlFlow candidate_decimal_bytes
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def digitAt (s : Slice U8) (i : Nat) : Prop :=
  48 ≤ s.val[i]!.val ∧ s.val[i]!.val ≤ 57

def digits (s : Slice U8) : Prop := ∀ j < s.length, digitAt s j

def canonical (s : Slice U8) : Prop :=
  0 < s.length ∧ (s.length ≤ 1 ∨ s.val[0]!.val ≠ 48) ∧ digits s

theorem scan_spec (s : Slice U8) (i : Usize) (hi : i.val ≤ s.length)
    (hp : ∀ j < i.val, digitAt s j) :
    canonical_decimal_bytes_loop0 s i ⦃ r => r = true ↔ digits s ⦄ := by
  unfold canonical_decimal_bytes_loop0
  apply loop.spec_decr_nat (fun j : Usize => s.length - j.val)
    (fun j => j.val ≤ s.length ∧ ∀ k < j.val, digitAt s k) _ _ _ ?_ ⟨hi,hp⟩
  intro j hj
  obtain ⟨hj,hp⟩ := hj
  unfold canonical_decimal_bytes_loop0.body
  dsimp only
  split
  next h =>
    have hl : j.val < s.length := h
    apply WP.spec_bind (Slice.index_usize_spec s j hl)
    intro b hb
    have hb' : b = s.val[j.val]! := by rw [hb, getElem!_pos s.val j.val hl]
    split
    next h =>
      have hbad : b.val < 48 := by simpa using h
      simp only [WP.spec_ok]
      constructor
      · intro hf; contradiction
      · intro ha
        have hd := ha j.val hl
        unfold digitAt at hd
        rw [← hb'] at hd
        omega
    next h =>
      have hmin : 48 ≤ b.val := by simpa using h
      split
      next h =>
        have hbad : 57 < b.val := by simpa using h
        simp only [WP.spec_ok]
        constructor
        · intro hf; contradiction
        · intro ha
          have hd := ha j.val hl
          unfold digitAt at hd
          rw [← hb'] at hd
          omega
      next h =>
        have hmax : b.val ≤ 57 := by simpa using h
        apply WP.spec_bind (Usize.add_spec (x:=j) (y:=1#usize) (by have := s.property; scalar_tac))
        intro next hn
        have hn' : next.val = j.val+1 := by simpa using hn
        simp only [WP.spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        intro k hk
        by_cases he : k = j.val
        · subst k
          unfold digitAt
          rw [← hb']
          exact ⟨hmin,hmax⟩
        · exact hp k (by omega)
  next h =>
    have h' : ¬ j.val < s.length := h
    simp only [WP.spec_ok]
    constructor
    · intro _ k hk
      exact hp k (by omega)
    · intro _; trivial

theorem scan_loops_equal (s : Slice U8) (i : Usize) :
    canonical_decimal_bytes_loop1 s i = canonical_decimal_bytes_loop0 s i := rfl

theorem canonical_decimal_bytes_spec (s : Slice U8) :
    canonical_decimal_bytes s ⦃ r => r = true ↔ canonical s ⦄ := by
  unfold canonical_decimal_bytes
  apply WP.spec_bind (core.slice.Slice.is_empty_spec s)
  intro b hb
  split
  next he =>
    have hz : s.length = 0 := by simpa [he] using hb
    simp [WP.spec_ok,canonical,hz]
  next he =>
    have hpos : 0 < s.length := Nat.pos_of_ne_zero (fun hz => he ((Iff.of_eq hb).mpr hz))
    dsimp only
    split
    next h =>
      have hl : 1 < s.length := by simpa using h
      apply WP.spec_bind (Slice.index_usize_spec s 0#usize (by simpa using hpos))
      intro b hb
      have hw : b = s.val[0]! := by rw [hb]; simp [getElem!_pos s.val 0 hpos]
      split
      next hz =>
        have hzero : b.val = 48 := by rw [hz]; rfl
        simp only [WP.spec_ok]
        constructor
        · intro hf; contradiction
        · intro hc
          rcases hc.2.1 with h | h
          · omega
          · exact False.elim (h (by rw [← hw]; exact hzero))
      next hn =>
        have hnonzero : b.val ≠ 48 := by simpa using hn
        apply WP.spec_mono (scan_spec s 0#usize (by simp) (by simp))
        intro r hr
        rw [hr]
        exact ⟨fun hd => ⟨hpos,Or.inr (by rw [← hw]; exact hnonzero),hd⟩, fun hc => hc.2.2⟩
    next h =>
      have hl : s.length ≤ 1 := by simpa using h
      rw [scan_loops_equal]
      apply WP.spec_mono (scan_spec s 0#usize (by simp) (by simp))
      intro r hr
      simp [canonical,hpos,hl,hr]

/-- Unbounded mathematical decimal accumulation. No machine overflow. -/
def decimalFold (bs : List U8) (v : Nat) : Nat :=
  bs.foldl (fun a b => 10*a+(b.val-48)) v

def decimalValue (bs : List U8) : Nat := decimalFold bs 0

theorem decimal_fold_ge (bs : List U8) (a : Nat) : a ≤ decimalFold bs a := by
  induction bs generalizing a with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    change a ≤ decimalFold bs (10*a+(b.val-48))
    exact Nat.le_trans (by omega) (ih _)

theorem decimal_prefix_step (bs : List U8) (i : Nat) (h : i < bs.length) :
    decimalValue (bs.take (i+1)) = 10*decimalValue (bs.take i)+(bs[i]!.val-48) := by
  rw [List.take_succ_eq_append_getElem h, decimalValue, decimalFold, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, getElem!_pos bs i h]
  rfl

theorem decimal_prefix_le (bs : List U8) (i : Nat) :
    decimalValue (bs.take i) ≤ decimalValue bs := by
  conv => rhs; rw [← List.take_append_drop i bs]
  unfold decimalValue decimalFold
  rw [List.foldl_append]
  exact decimal_fold_ge _ _

def decodePost (s : Slice U8) (r : Option U64) : Prop :=
  match r with
  | none => U64.max < decimalValue s.val
  | some w => w.val = decimalValue s.val

theorem u64_max_word : core.num.U64.MAX.val = U64.max := by
  change (U64.ofNatCore U64.rMax _).val = U64.max
  rw [U64.ofNatCore_val_eq]
  rw [U64.max_eq]; rfl

theorem decode_loop_spec (s : Slice U8) (i : Usize) (v : U64) (hd : digits s)
    (hi : i.val ≤ s.length) (hv : v.val = decimalValue (s.val.take i.val)) :
    decode_decimal_u64_loop s i v ⦃ r => decodePost s r ⦄ := by
  unfold decode_decimal_u64_loop
  apply loop.spec_decr_nat (fun p : Usize × U64 => s.length - p.1.val)
    (fun p => p.1.val ≤ s.length ∧ p.2.val = decimalValue (s.val.take p.1.val)) _ _ _ ?_ ⟨hi,hv⟩
  rintro ⟨j,value⟩ ⟨hj,hval⟩
  dsimp only at hj hval ⊢
  unfold decode_decimal_u64_loop.body
  dsimp only
  split
  next h =>
    have hl : j.val < s.length := h
    apply WP.spec_bind (Slice.index_usize_spec s j hl)
    intro b hb
    have hb' : b = s.val[j.val]! := by rw [hb,getElem!_pos s.val j.val hl]
    have hd' := hd j.val hl
    unfold digitAt at hd'
    rw [← hb'] at hd'
    apply WP.spec_bind (U8.sub_spec (x:=b) (y:=48#u8) (by scalar_tac))
    intro digit8 hd8
    apply WP.spec_bind (UScalar.cast_inBounds_spec .U64 digit8 (by scalar_tac))
    intro digit hd64
    have hdigit : digit.val = b.val-48 := by scalar_tac
    have hsmall : digit.val ≤ 9 := by omega
    apply WP.spec_bind (U64.sub_spec (x:=core.num.U64.MAX) (y:=digit) (by rw [u64_max_word,U64.max_eq]; omega))
    intro rest hrest
    have hrest' : rest.val = U64.max-digit.val := by rw [← u64_max_word]; exact hrest.1
    apply WP.spec_bind (U64.div_spec rest (y:=10#u64) (by decide))
    intro limit hlimit
    have hlimit' : limit.val = (U64.max-digit.val)/10 := by simpa [hrest'] using hlimit
    have hstep : decimalValue (s.val.take (j.val+1)) = 10*value.val+digit.val := by
      rw [decimal_prefix_step _ _ hl, ← hval, ← hb', hdigit]
    split
    next h =>
      have hov : limit.val < value.val := h
      have hmax : U64.max < 10*value.val+digit.val := by
        rw [U64.max_eq] at hlimit' ⊢
        omega
      simp only [WP.spec_ok,decodePost]
      have hp := decimal_prefix_le s.val (j.val+1)
      omega
    next h =>
      have hle : value.val ≤ limit.val := by simpa using h
      have hs : value.val*10+digit.val ≤ U64.max := by
        rw [U64.max_eq] at hlimit' ⊢
        omega
      apply WP.spec_bind (U64.mul_spec (x:=value) (y:=10#u64) (by scalar_tac))
      intro times ht
      apply WP.spec_bind (U64.add_spec (x:=times) (y:=digit) (by scalar_tac))
      intro v' hv'
      apply WP.spec_bind (Usize.add_spec (x:=j) (y:=1#usize) (by have := s.property; scalar_tac))
      intro j' hj'
      have hnext : j'.val = j.val+1 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨⟨by omega,?_⟩,by omega⟩
      rw [hnext,hstep]
      scalar_tac
  next h =>
    have he : j.val = s.length := by scalar_tac
    simp only [WP.spec_ok,decodePost]
    rw [hval,he]
    exact congrArg decimalValue List.take_length

def fullDecodePost (s : Slice U8) (r : Option U64) : Prop :=
  match r with
  | none => ¬canonical s ∨ U64.max < decimalValue s.val
  | some w => canonical s ∧ w.val = decimalValue s.val

theorem decode_decimal_u64_spec (s : Slice U8) :
    decode_decimal_u64 s ⦃ r => fullDecodePost s r ⦄ := by
  unfold decode_decimal_u64
  apply WP.spec_bind (canonical_decimal_bytes_spec s)
  intro b hb
  split
  next h =>
    have hc : canonical s := hb.mp h
    apply WP.spec_mono (decode_loop_spec s 0#usize 0#u64 hc.2.2 (by simp) (by simp [decimalValue,decimalFold]))
    intro r hr
    cases r with
    | none => exact Or.inr hr
    | some w => exact ⟨hc,hr⟩
  next h =>
    simp only [WP.spec_ok,fullDecodePost]
    exact Or.inl (fun hc => h (hb.mpr hc))

end AxiomADResearch.NativeDecimalCandidateProof
