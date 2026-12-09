import Std

/-! Independent wire refinement for the round-81 adapter. `encodeLine` and
`parseLine` below are the adapter definitions with private visibility removed.
`parseLineChars` is a proposed replacement with a proved round trip. -/
namespace AxiomADResearch.NativeWireRefinement

set_option autoImplicit false

def encodeLine (xs : List Nat) : String := String.intercalate " " (xs.map toString)

def parseLine (line : String) : Option (List Nat) := do
  let fields ← (line.splitOn " ").mapM String.toNat?
  if fields.length > 256 || fields.any (· ≥ 2^64) || encodeLine fields != line then none else some fields

/-- The common canonical admission condition. -/
def Admissible (xs : List Nat) : Prop := xs ≠ [] ∧ xs.length ≤ 256 ∧ ∀ x ∈ xs, x < 2^64

theorem parseLine_exact (s : String) (xs : List Nat) (h : parseLine s = some xs) :
    encodeLine xs = s := by
  unfold parseLine at h
  cases hp : (s.splitOn " ").mapM String.toNat? with
  | none => simp [hp] at h
  | some fields =>
    rw [hp] at h
    change (if fields.length > 256 || fields.any (· ≥ 2^64) || encodeLine fields != s then none else some fields) = some xs at h
    split at h
    next _ => contradiction
    next hn => cases h; simp_all

theorem parseLine_limits (s : String) (xs : List Nat) (h : parseLine s = some xs) :
    xs.length ≤ 256 ∧ ∀ x ∈ xs, x < 2^64 := by
  unfold parseLine at h
  cases hp : (s.splitOn " ").mapM String.toNat? with
  | none => simp [hp] at h
  | some fields =>
    rw [hp] at h
    change (if fields.length > 256 || fields.any (· ≥ 2^64) || encodeLine fields != s then none else some fields) = some xs at h
    split at h
    next _ => contradiction
    next hn => cases h; simp_all

theorem parseLine_unique (s t : String) (xs : List Nat)
    (hs : parseLine s = some xs) (ht : parseLine t = some xs) : s = t :=
  (parseLine_exact s xs hs).symm.trans (parseLine_exact t xs ht)

theorem decimal_roundtrip (n : Nat) : (toString n).toNat? = some n := by simp

theorem decimal_injective (a b : Nat) (h : toString a = toString b) : a = b := by
  simpa using congrArg String.toNat? h

theorem decimal_fields_roundtrip (xs : List Nat) :
    (xs.map (fun n => toString n)).mapM String.toNat? = some xs := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    simp only [List.map_cons, List.mapM_cons, decimal_roundtrip, ih]
    rfl

theorem decimal_no_space (n : Nat) : ' ' ∉ (toString n).toList := by
  intro h
  have hd : (' ').isDigit = true := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) (by simpa using h)
  contradiction

/-- Modern character splitter, whose correctness lemmas are available in Lean. -/
def splitFields (s : String) : List String := (s.split ' ').toList.map String.Slice.copy

theorem split_encode (xs : List Nat) (hne : xs ≠ []) :
    splitFields (encodeLine xs) = xs.map (fun n => toString n) := by
  unfold splitFields encodeLine
  change ((String.intercalate (String.singleton ' ') (xs.map toString)).split ' ').toList.map String.Slice.copy = _
  rw [String.toList_split_intercalate]
  · simp [hne]
  · intro s hs
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hs
    exact decimal_no_space n

def parseLineChars (line : String) : Option (List Nat) := do
  let fields ← (splitFields line).mapM String.toNat?
  if fields.length > 256 || fields.any (· ≥ 2^64) || encodeLine fields != line then none else some fields

theorem parseLineChars_complete (xs : List Nat) (h : Admissible xs) :
    parseLineChars (encodeLine xs) = some xs := by
  unfold parseLineChars
  rw [split_encode xs h.1, decimal_fields_roundtrip]
  simp [h.2.1]
  exact h.2.2

theorem parseLineChars_sound (s : String) (xs : List Nat) (h : parseLineChars s = some xs) :
    encodeLine xs = s ∧ xs.length ≤ 256 ∧ ∀ x ∈ xs, x < 2^64 := by
  unfold parseLineChars at h
  cases hp : (splitFields s).mapM String.toNat? with
  | none => simp [hp] at h
  | some fields =>
    rw [hp] at h
    change (if fields.length > 256 || fields.any (· ≥ 2^64) || encodeLine fields != s then none else some fields) = some xs at h
    split at h
    next _ => contradiction
    next hn => cases h; simp_all


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def takeExact (n : Nat) (xs : List Nat) : Option (List Nat × List Nat) :=
  if n ≤ xs.length then some (xs.take n,xs.drop n) else none

-- Independent numeric-field model, not the Rust standard-library text parser.
def radiusFields (rs : List (Nat × Nat)) : List Nat :=
  rs.flatMap fun p => [p.1,p.2]

def readRadiusPairs : Nat → List Nat → Option (List (Nat × Nat) × List Nat)
  | 0,xs => some ([],xs)
  | n+1,a::b::xs => do
    if b == 0 then none else
      let (rs,tail) ← readRadiusPairs n xs
      some ((a,b)::rs,tail)
  | _+1,_ => none

def receiptFields (packet : List Nat) (rs : List (Nat × Nat)) : List Nat :=
  [packet.length] ++ packet ++ [rs.length] ++ radiusFields rs

def readReceiptFields (packet xs : List Nat) : Option (List (Nat × Nat)) := do
  match xs with
  | n::rest =>
    if n != packet.length then none else
      let (echo,tail) ← takeExact n rest
      if echo != packet then none else
        match tail with
        | k::fields =>
          if k == 0 || k > 49 then none else
            let (rs,last) ← readRadiusPairs k fields
            if last.isEmpty then some rs else none
        | _ => none
  | _ => none

theorem take_exact_sound (n : Nat) (xs ys zs : List Nat) (h : takeExact n xs = some (ys,zs)) :
  ys.length = n ∧ ys ++ zs = xs := by
  unfold takeExact at h
  split at h
  next hn =>
    cases h
    exact ⟨by simp [List.length_take, Nat.min_eq_left hn], List.take_append_drop _ _⟩
  next _ => contradiction

theorem take_exact_append (xs ys : List Nat) : takeExact xs.length (xs ++ ys) = some (xs,ys) := by
  simp [takeExact]

theorem take_exact_reject (n : Nat) (xs : List Nat) (h : xs.length < n) : takeExact n xs = none := by
  simp [takeExact, Nat.not_le.mpr h]

theorem radius_pairs_complete (rs : List (Nat × Nat)) (tail : List Nat) (h : ∀ r ∈ rs, r.2 ≠ 0) :
  readRadiusPairs rs.length (radiusFields rs ++ tail) = some (rs,tail) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨a,b⟩
    have hb := h (a,b) (by simp)
    have ht : ∀ x ∈ rs, x.2 ≠ 0 := fun x hx => h x (by simp [hx])
    change readRadiusPairs (rs.length+1) (a::b::(radiusFields rs ++ tail)) = some ((a,b)::rs,tail)
    simp [readRadiusPairs,hb,ih ht]

theorem radius_pairs_sound (n : Nat) (xs : List Nat) (rs : List (Nat × Nat)) (tail : List Nat)
(h : readRadiusPairs n xs = some (rs,tail)) :
  rs.length = n ∧ (∀ r ∈ rs, r.2 ≠ 0) ∧ radiusFields rs ++ tail = xs := by
  induction n generalizing xs rs tail with
  | zero =>
    simp [readRadiusPairs] at h
    obtain ⟨ha,hb⟩ := h
    subst rs; subst tail; simp [radiusFields]
  | succ n ih =>
    cases xs with
    | nil => simp [readRadiusPairs] at h
    | cons a xs =>
      cases xs with
      | nil => simp [readRadiusPairs] at h
      | cons b xs =>
        by_cases hb : b = 0
        · simp [readRadiusPairs,hb] at h
        · cases ht : readRadiusPairs n xs with
          | none => simp [readRadiusPairs,hb,ht] at h
          | some pair =>
            rcases pair with ⟨more,rest⟩
            simp [readRadiusPairs,hb,ht] at h
            obtain ⟨ha,hz⟩ := h
            subst rs; subst tail
            obtain ⟨hl,hall,he⟩ := ih xs more rest ht
            refine ⟨by simp [hl], ?_, ?_⟩
            · intro r hr
              rcases List.mem_cons.mp hr with hr | hr
              · subst r; exact hb
              · exact hall r hr
            · change a::b::(radiusFields more ++ rest) = a::b::xs
              rw [he]

theorem radius_fields_length (rs : List (Nat × Nat)) : (radiusFields rs).length = 2 * rs.length := by
  induction rs <;> simp_all [radiusFields] <;> omega

theorem receipt_reference_complete (packet : List Nat) (rs : List (Nat × Nat)) (hn : rs ≠ []) (hl : rs.length ≤ 49)
(h : ∀ r ∈ rs, r.2 ≠ 0) : readReceiptFields packet (receiptFields packet rs) = some rs := by
  have hp : rs.length ≠ 0 := by simpa using hn
  have hh := radius_pairs_complete rs [] h
  simp only [List.append_nil] at hh
  simp [readReceiptFields,receiptFields,take_exact_append,hp,Nat.not_lt.mpr hl,hh,List.append_assoc]

theorem receipt_reference_sound (packet xs : List Nat) (rs : List (Nat × Nat)) (h : readReceiptFields packet xs = some rs) :
  receiptFields packet rs = xs ∧ 0 < rs.length ∧ rs.length ≤ 49 ∧ ∀ r ∈ rs, r.2 ≠ 0 := by
  cases xs with
  | nil => simp [readReceiptFields] at h
  | cons n xs =>
    by_cases hn : n = packet.length
    · subst n
      cases ht : takeExact packet.length xs with
      | none => simp [readReceiptFields,ht] at h
      | some pair =>
        rcases pair with ⟨echo,tail⟩
        by_cases he : echo = packet
        · subst echo
          obtain ⟨_,hxs⟩ := take_exact_sound packet.length xs packet tail ht
          cases tail with
          | nil => simp [readReceiptFields,ht] at h
          | cons k fields =>
            by_cases hk : k = 0 ∨ 49 < k
            · simp [readReceiptFields,ht,hk] at h
            · cases hr : readRadiusPairs k fields with
              | none => simp [readReceiptFields,ht,hk,hr] at h
              | some pair =>
                rcases pair with ⟨more,last⟩
                simp [readReceiptFields,ht,hk,hr] at h
                obtain ⟨hl,hm⟩ := h
                subst last; subst more
                obtain ⟨hlen,hall,hfields⟩ := radius_pairs_sound k fields rs [] hr
                refine ⟨?_,by omega,by omega,hall⟩
                simp only [receiptFields,List.singleton_append,List.cons.injEq,true_and]
                rw [← hxs,hlen,← hfields,List.append_nil]
                simp [List.append_assoc]
        · simp [readReceiptFields,ht,he] at h
    · simp [readReceiptFields,hn] at h

end AxiomADResearch.NativeWireRefinement
