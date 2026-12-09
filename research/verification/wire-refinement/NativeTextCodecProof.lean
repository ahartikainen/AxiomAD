import NativeCertifiedText
import NativeWireRefinement

namespace AxiomADResearch.NativeTextCodecProof
open NativeCertifiedText

set_option autoImplicit false

theorem encode_reference (xs : List Nat) : encodeLine xs = NativeWireRefinement.encodeLine xs := rfl

theorem parse_reference (s : String) : parseLine s = NativeWireRefinement.parseLineChars s := rfl

theorem request_text_complete (xs : List Nat) (h : NativeWireRefinement.Admissible xs) :
    parseLine (encodeLine xs) = some xs := NativeWireRefinement.parseLineChars_complete xs h

theorem request_text_sound (s : String) (xs : List Nat) (h : parseLine s = some xs) :
    encodeLine xs = s ∧ xs.length ≤ 256 ∧ ∀ x ∈ xs, x < 2^64 :=
  NativeWireRefinement.parseLineChars_sound s xs h

theorem request_text_unique (s t : String) (xs : List Nat)
    (hs : parseLine s = some xs) (ht : parseLine t = some xs) : s = t :=
  (request_text_sound s xs hs).1.symm.trans (request_text_sound t xs ht).1

theorem receipt_line_fields (packet : List Nat) (rs : List (Nat × Nat)) :
    splitFields (receiptLine packet rs) = "AXIOMAD-CERT-1" :: (NativeWireRefinement.receiptFields packet rs).map toString := by
  unfold splitFields receiptLine
  change ((String.intercalate (String.singleton ' ') ("AXIOMAD-CERT-1" :: (NativeWireRefinement.receiptFields packet rs).map toString)).split ' ').toList.map String.Slice.copy = _
  rw [String.toList_split_intercalate]
  · simp
  · intro s hs
    rcases List.mem_cons.mp hs with h | h
    · subst s; decide
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
      exact NativeWireRefinement.decimal_no_space n

/-- Independent reader for a receipt LINE (not including the transport LF).
It deliberately accepts unbounded natural radii, not just machine words.
The exact echo and nonzero denominators are checked by the numeric reader. -/
def parseReceiptLine (packet : List Nat) (s : String) : Option (List (Nat × Nat)) := do
  match splitFields s with
  | "AXIOMAD-CERT-1" :: fields =>
    let ns ← fields.mapM String.toNat?
    let rs ← NativeWireRefinement.readReceiptFields packet ns
    if receiptLine packet rs = s then some rs else none
  | _ => none

theorem receipt_line_complete (packet : List Nat) (rs : List (Nat × Nat))
    (hn : rs ≠ []) (hl : rs.length ≤ 49) (hd : ∀ r ∈ rs, r.2 ≠ 0) :
    parseReceiptLine packet (receiptLine packet rs) = some rs := by
  unfold parseReceiptLine
  rw [receipt_line_fields]
  change (do let ns ← ((NativeWireRefinement.receiptFields packet rs).map (fun n => toString n)).mapM String.toNat?; let r ← NativeWireRefinement.readReceiptFields packet ns; if receiptLine packet r = receiptLine packet rs then some r else none) = some rs
  rw [NativeWireRefinement.decimal_fields_roundtrip]
  change (do let r ← NativeWireRefinement.readReceiptFields packet (NativeWireRefinement.receiptFields packet rs); if receiptLine packet r = receiptLine packet rs then some r else none) = some rs
  rw [NativeWireRefinement.receipt_reference_complete packet rs hn hl hd]
  simp

theorem receipt_line_sound (packet : List Nat) (s : String) (rs : List (Nat × Nat))
    (h : parseReceiptLine packet s = some rs) :
    receiptLine packet rs = s ∧ 0 < rs.length ∧ rs.length ≤ 49 ∧ ∀ r ∈ rs, r.2 ≠ 0 := by
  unfold parseReceiptLine at h
  cases hf : splitFields s with
  | nil => simp [hf] at h
  | cons marker fields =>
    by_cases hm : marker = "AXIOMAD-CERT-1"
    · subst marker
      rw [hf] at h
      simp only [Option.bind_eq_bind] at h
      cases hd : fields.mapM String.toNat? with
      | none => simp [hd] at h
      | some ns =>
        simp only [hd, Option.bind_some] at h
        cases hr : NativeWireRefinement.readReceiptFields packet ns with
        | none => simp [hr] at h
        | some more =>
          simp only [hr, Option.bind_some] at h
          split at h
          next he =>
            cases h
            exact ⟨he,(NativeWireRefinement.receipt_reference_sound packet ns rs hr).2⟩
          next _ => contradiction
    · simp [hf,hm] at h

theorem receipt_line_unique (packet : List Nat) (s t : String) (rs : List (Nat × Nat))
    (hs : parseReceiptLine packet s = some rs) (ht : parseReceiptLine packet t = some rs) : s = t :=
  (receipt_line_sound packet s rs hs).1.symm.trans (receipt_line_sound packet t rs ht).1

theorem radius_pairs_den_nonzero (rs : List Rat) :
    ∀ p ∈ radiusPairs rs, p.2 ≠ 0 := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact q.den_nz

theorem radius_pairs_exact (rs : List Rat) (h : ∀ q ∈ rs, 0 ≤ q.num) :
    (radiusPairs rs).map (fun p => mkRat (Int.ofNat p.1) p.2) = rs := by
  induction rs with
  | nil => rfl
  | cons q qs ih =>
    have hq := h q (by simp)
    have hs : ∀ r ∈ qs, 0 ≤ r.num := fun r hr => h r (by simp [hr])
    change mkRat (Int.ofNat q.num.toNat) q.den ::
      (radiusPairs qs).map (fun p => mkRat (Int.ofNat p.1) p.2) = q::qs
    have he : Int.ofNat q.num.toNat = q.num := by
      change (q.num.toNat : Int) = q.num
      exact Int.toNat_of_nonneg hq
    rw [he, Rat.mkRat_self, ih hs]

theorem encode_receipt_complete (packet : List Nat) (rs : List Rat)
    (hn : rs ≠ []) (hl : rs.length ≤ 49) (h : ∀ q ∈ rs, 0 ≤ q.num) :
    encodeReceipt packet rs = some (receiptLine packet (radiusPairs rs)) := by
  have ha : rs.any (fun q => q.num < 0) = false := by
    simp [List.any_eq_false]
    exact fun q hq => Rat.num_nonneg.mp (h q hq)
  simp [encodeReceipt,hn,Nat.not_lt.mpr hl,ha]

theorem encode_receipt_sound (packet : List Nat) (rs : List Rat) (s : String)
    (h : encodeReceipt packet rs = some s) :
    s = receiptLine packet (radiusPairs rs) ∧ rs ≠ [] ∧ rs.length ≤ 49 ∧ ∀ q ∈ rs, 0 ≤ q.num := by
  unfold encodeReceipt at h
  split at h
  next _ => contradiction
  next hg =>
    have he := Option.some.inj h
    subst s
    simp at hg
    exact ⟨rfl,hg.1.1,hg.1.2,fun q hq => Rat.num_nonneg.mpr (hg.2 q hq)⟩

/-- The actual production encoder preserves the exact rational numbers in
    their original order, including numerators/denominators larger than u64.
    This theorem composes with the independent receipt-line reader. -/
theorem encode_receipt_roundtrip (packet : List Nat) (rs : List Rat) (s : String)
    (h : encodeReceipt packet rs = some s) :
    ∃ ps, parseReceiptLine packet s = some ps ∧
      ps.map (fun p => mkRat (Int.ofNat p.1) p.2) = rs := by
  obtain ⟨rfl,hn,hl,hr⟩ := encode_receipt_sound packet rs s h
  refine ⟨radiusPairs rs, ?_, radius_pairs_exact rs hr⟩
  apply receipt_line_complete
  · simpa [radiusPairs] using hn
  · simpa [radiusPairs] using hl
  · exact radius_pairs_den_nonzero rs

end AxiomADResearch.NativeTextCodecProof
