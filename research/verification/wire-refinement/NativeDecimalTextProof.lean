import NativeDecimalCandidateProof
import NativeCertifiedText

namespace AxiomADResearch.NativeDecimalTextProof
open Aeneas Aeneas.Std Result candidate_decimal_bytes NativeDecimalCandidateProof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- The actual Rust formatting guard accepts precisely canonical decimal
bytes with the original mathematical word value. No assumption on the
candidate formatter is necessary for this postcondition. -/
theorem decimal_matches_spec (s : Slice U8) (word : U64) :
    decimal_matches s word ⦃ r => r = true ↔ canonical s ∧ decimalValue s.val = word.val ⦄ := by
  unfold decimal_matches
  apply WP.spec_bind (decode_decimal_u64_spec s)
  intro result hr
  cases result with
  | none =>
    simp only [WP.spec_ok,Bool.false_eq_true,false_iff]
    rintro ⟨hc,he⟩
    rcases hr with h | h
    · exact h hc
    · rw [he] at h
      have := word.hBounds
      scalar_tac
  | some value =>
    simp only [WP.spec_ok,decide_eq_true_eq]
    obtain ⟨hc,hv⟩ := hr
    rw [← hv]
    simp [hc]
    exact ⟨congrArg (fun w : U64 => w.val), UScalar.eq_of_val_eq⟩

-- A digit is ASCII, so its value is also its Unicode codepoint. The
-- abstract byte-to-character map here is explicit; process UTF-8 transport
-- and Rust String construction remain a separate trusted boundary.
def asciiChars (bs : List U8) : List Char := bs.map (fun b => (b.val-48).digitChar)

def asciiText (bs : List U8) : String := String.ofList (asciiChars bs)

theorem digits_mem (s : Slice U8) (h : digits s) : ∀ b ∈ s.val, 48 ≤ b.val ∧ b.val ≤ 57 := by
  intro b hb
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hb
  have hd := h i hi
  unfold digitAt at hd
  rw [getElem!_pos s.val i hi, he] at hd
  exact hd

theorem ascii_digit_codepoint (b : U8) (h : 48 ≤ b.val ∧ b.val ≤ 57) :
    (b.val-48).digitChar.toNat = b.val := by
  rw [Nat.toNat_digitChar_of_lt_ten (by omega)]
  omega

theorem ascii_digits (bs : List U8) (h : ∀ b ∈ bs, 48 ≤ b.val ∧ b.val ≤ 57) :
    ∀ c ∈ asciiChars bs, c.isDigit := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  have hb' := h b hb
  rw [Nat.isDigit_digitChar, decide_eq_true_eq]
  omega

theorem ascii_fold (bs : List U8) (init : Nat) (h : ∀ b ∈ bs, 48 ≤ b.val ∧ b.val ≤ 57) :
    Nat.ofDigitChars 10 (asciiChars bs) init = decimalFold bs init := by
  induction bs generalizing init with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht : ∀ a ∈ bs, 48 ≤ a.val ∧ a.val ≤ 57 := fun a ha => h a (by simp [ha])
    change Nat.ofDigitChars 10 ((b.val-48).digitChar :: asciiChars bs) init = decimalFold bs (10*init+(b.val-48))
    rw [Nat.ofDigitChars_cons_digitChar_of_lt_ten (by omega)]
    exact ih _ ht

theorem ascii_text_value (s : Slice U8) (h : canonical s) :
    (asciiText s.val).toNat? = some (decimalValue s.val) := by
  have hd := digits_mem s h.2.2
  have hne : asciiText s.val ≠ "" := by
    intro he
    have hl := congrArg String.toList he
    simp [asciiText,asciiChars] at hl
    have hp := h.1
    simp [hl] at hp
  have hc : ∀ c ∈ (asciiText s.val).toList, c.isDigit := by
    simpa [asciiText] using ascii_digits s.val hd
  have hu : '_' ∉ (asciiText s.val).toList := by
    intro he
    have := hc '_' he
    contradiction
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hne hc), List.filter_bne_eq_self_of_not_mem hu]
  simpa [asciiText,decimalValue] using congrArg some (ascii_fold s.val 0 hd)

theorem decimal_matches_text_spec (s : Slice U8) (word : U64) :
    decimal_matches s word ⦃ r =>
      (r = true ↔ canonical s ∧ decimalValue s.val = word.val) ∧
      (r = true → (asciiText s.val).toNat? = some word.val) ⦄ := by
  apply WP.spec_mono (decimal_matches_spec s word)
  intro r hr
  refine ⟨hr,?_⟩
  intro h
  obtain ⟨hc,he⟩ := hr.mp h
  rw [ascii_text_value s hc, he]

end AxiomADResearch.NativeDecimalTextProof
