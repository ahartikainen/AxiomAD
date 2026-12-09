import NativeCertifiedRequest
import NativeGroupWordsProof

/-! Unlike the historical reference copy, these conclusions mention the actual
kernel constants used by `certifyPacket`. The existing packet implementation
and all its previously locked theorem statements are unchanged. -/
namespace AxiomADResearch.NativeProductionPacketProof
open Aeneas Aeneas.Std Result group_words NativeCertifiedRequest
open NativeGroupWordsProof (groupValid groupFits groupCode groupPost append_group_spec append_words_spec appendPost)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

-- The two small scalar codecs are definitionally identical, not merely
-- textually copied. These proofs use the actual production names.
theorem word_list_roundtrip (ws : List U64) : (ws.map (·.val)).mapM asWord = some ws :=
  NativePacketCodecRefinement.word_list_roundtrip ws

theorem take_exact_append (xs ys : List Nat) : takeExact xs.length (xs ++ ys) = some (xs,ys) :=
  NativePacketCodecRefinement.take_exact_append xs ys

theorem read_ops_complete (rows : List (List Nat)) (tail : List Nat) (h : ∀ r ∈ rows, r.length = 3) :
  readOps rows.length (rows.flatten ++ tail) = some (rows,tail) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have hr := h row (by simp)
    have hs : ∀ r ∈ rows, r.length = 3 := fun r hm => h r (by simp [hm])
    obtain ⟨a,b,c,he⟩ : ∃ a b c, row = [a,b,c] := by
      cases row with
      | nil => simp at hr
      | cons a row =>
        cases row with
        | nil => simp at hr
        | cons b row =>
          cases row with
          | nil => simp at hr
          | cons c row =>
            have hz : row = [] := by simpa using hr
            exact ⟨a,b,c,by simp [hz]⟩
    subst row
    simp [readOps, ih hs]

def asProductionGroup (tag : U64) (active : Bool) (words direction : Slice U64) : GroupSpec :=
  ⟨tag.val,words.val,active,direction.val⟩

theorem group_code_production (tag : U64) (active : Bool) (words direction : Slice U64) :
    groupCode tag active words direction = (asProductionGroup tag active words direction).code := rfl

theorem group_valid_production (tag : U64) (active : Bool) (words direction : Slice U64)
    (h : groupValid tag active words.length direction.length) :
    (asProductionGroup tag active words direction).valid = true ∧ (asProductionGroup tag active words direction).words.length ≤ 24 :=
  NativeGroupWordsProof.group_valid_reference tag active words direction h

theorem group_valid_width (g : GroupSpec) (h : g.valid = true) : 0 < g.words.length := by
  unfold GroupSpec.valid at h; simp at h; omega

theorem group_valid_active (g : GroupSpec) (h : g.valid = true) (ha : g.active = true) : g.direction.length = g.words.length := by
  simp [GroupSpec.valid, ha] at h; exact h.2

theorem group_valid_inactive (g : GroupSpec) (h : g.valid = true) (ha : g.active = false) : g.direction = [] := by
  simp [GroupSpec.valid, ha] at h; exact h.2

theorem read_group_complete (g : GroupSpec) (tail : List Nat) (hv : g.valid = true) (hm : g.words.length ≤ 24) :
  readGroup (g.code ++ tail) = some (g,tail) := by
  have hp := group_valid_width g hv
  rcases g with ⟨s,ws,a,ds⟩
  change 0 < ws.length at hp
  change ws.length ≤ 24 at hm
  cases a with
  | false =>
    have hd : ds = [] := group_valid_inactive ⟨s,ws,false,ds⟩ hv rfl
    subst ds
    have ht := take_exact_append (ws.map (·.val)) tail
    rw [List.length_map] at ht
    have ht0 : takeExact 0 tail = some ([],tail) := by simp [takeExact]
    simp [GroupSpec.code, List.append_assoc, readGroup, Nat.ne_of_gt hp, Nat.not_lt.mpr hm, ht, ht0, ← List.mapM_map, word_list_roundtrip, hv]
  | true =>
    have hd : ds.length = ws.length := group_valid_active ⟨s,ws,true,ds⟩ hv rfl
    have ht := take_exact_append (ws.map (·.val)) (ds.map (·.val) ++ tail)
    rw [List.length_map] at ht
    have ht2 := take_exact_append (ds.map (·.val)) tail
    rw [List.length_map,hd] at ht2
    change readGroup (s::ws.length::1::(ws.map (·.val) ++ ds.map (·.val) ++ tail)) = _
    rw [List.append_assoc]
    simp [readGroup, Nat.ne_of_gt hp, Nat.not_lt.mpr hm, ht, ht2, ← List.mapM_map, word_list_roundtrip, hv]

theorem read_groups_complete (gs : List GroupSpec) (tail : List Nat)
    (h : ∀ g ∈ gs, g.valid = true ∧ g.words.length ≤ 24) :
    readGroups gs.length (gs.flatMap GroupSpec.code ++ tail) = some (gs,tail) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hv,hm⟩ := h g (by simp)
    have hr : ∀ x ∈ gs, x.valid = true ∧ x.words.length ≤ 24 := fun x hx => h x (by simp [hx])
    simp [readGroups, List.append_assoc, read_group_complete g _ hv hm, ih hr]

theorem decode_encode_complete (p : Packet)
    (hg : ∀ g ∈ p.request.groups, g.valid = true ∧ g.words.length ≤ 24)
    (hn : p.request.inputs.length + p.request.literals.length ≤ 24)
    (ho : p.request.ops.length ≤ 12)
    (hr : ∀ row ∈ p.request.ops, row.length = 3)
    (ht : p.request.toleranceDen ≠ 0)
    (hw : p.observed.length ≤ 49) : decode (encode p) = some p := by
  have hi : ∀ g ∈ p.request.inputs, g.valid = true ∧ g.words.length ≤ 24 := fun g h => hg g (by simp [PublicRequest.groups,h])
  have hl : ∀ g ∈ p.request.literals, g.valid = true ∧ g.words.length ≤ 24 := fun g h => hg g (by simp [PublicRequest.groups,h])
  rcases p with ⟨⟨ins,lits,ops,o,reuse,tn,td⟩,ws⟩
  have hn' : ¬ 24 < ins.length + lits.length := Nat.not_lt.mpr hn
  have ho' : ¬ 12 < ops.length := Nat.not_lt.mpr ho
  have hw' : ¬ 49 < ws.length := Nat.not_lt.mpr hw
  cases reuse <;> simp_all [decode,decodeUnchecked,encode,PublicRequest.groups,List.flatMap_append,List.append_assoc,read_groups_complete,read_ops_complete,word_list_roundtrip, ← List.mapM_map] <;>
    simp [Nat.not_lt.mpr hn, Nat.not_lt.mpr ho, Nat.not_lt.mpr hw]

/-- Actual extracted Rust append, followed by the actual production Lean
    reader. No reference-copy translation remains in the conclusion. -/
theorem append_group_production_spec (out : alloc.vec.Vec U64) (tag : U64) (active : Bool)
    (words direction : Slice U64) (tail : List Nat) :
    append_group out tag active words direction ⦃ r =>
      groupPost out tag active words direction r ∧
      (r.1 = true → readGroup ((r.2.val.map (·.val)).drop out.length ++ tail) =
        some (asProductionGroup tag active words direction,tail)) ⦄ := by
  apply WP.spec_mono (append_group_spec out tag active words direction)
  intro r hr
  refine ⟨hr,?_⟩
  intro h
  have hc : r.2.val.map (·.val) = out.val.map (·.val) ++ groupCode tag active words direction := by
    simpa [h] using hr.2
  obtain ⟨hv,hm⟩ := group_valid_production tag active words direction (hr.1.mp h).1
  rw [hc,group_code_production]
  have he : out.length = (out.val.map (·.val)).length := by simp
  rw [he,List.drop_left]
  exact read_group_complete _ tail hv hm

/-- The append helper used for operation rows also decodes to the exact
    original production operation rows, without treating trailing fields as
    operations. The row framing premise is explicit. -/
theorem append_rows_production_spec (out : alloc.vec.Vec U64) (words : Slice U64)
    (rows : List (List Nat)) (tail : List Nat)
    (hwords : words.val.map (·.val) = rows.flatten) (hrows : ∀ r ∈ rows, r.length = 3) :
    append_words out words ⦃ r => appendPost out words r ∧
      (r.1 = true → readOps rows.length ((r.2.val.map (·.val)).drop out.length ++ tail) = some (rows,tail)) ⦄ := by
  apply WP.spec_mono (append_words_spec out words)
  intro r hr
  refine ⟨hr,?_⟩
  intro h
  have hc : r.2.val = out.val ++ words.val := by simpa [h] using hr.2
  rw [hc,List.map_append]
  have he : out.length = (out.val.map (·.val)).length := by simp
  rw [he,List.drop_left,hwords]
  exact read_ops_complete rows tail hrows

end AxiomADResearch.NativeProductionPacketProof
