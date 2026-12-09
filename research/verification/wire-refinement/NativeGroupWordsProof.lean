import GroupWords
import NativePacketCodecRefinement

namespace AxiomADResearch.NativeGroupWordsProof
open Aeneas Aeneas.Std Result ControlFlow group_words
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem append_loop_spec (base out : alloc.vec.Vec U64) (words : Slice U64) (i : Usize)
    (hi : i.val ≤ words.length) (hp : out.val = base.val ++ words.val.take i.val)
    (hcap : base.length + words.length ≤ 256) :
    append_words_loop out words i ⦃ r => r.val = base.val ++ words.val ⦄ := by
  unfold append_words_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => words.length - p.2.val)
    (fun p => p.2.val ≤ words.length ∧ p.1.val = base.val ++ words.val.take p.2.val) _ _ _ ?_ ⟨hi,hp⟩
  rintro ⟨v,j⟩ ⟨hj,hv⟩
  dsimp only at hj hv ⊢
  unfold append_words_loop.body
  dsimp only
  split
  next h =>
    have hl : j.val < words.length := h
    apply WP.spec_bind (Slice.index_usize_spec words j hl)
    intro w hw
    have hlen : v.length = base.length + j.val := by
      change v.val.length = base.val.length + j.val
      rw [hv, List.length_append, List.length_take, Nat.min_eq_left hj]
    apply WP.spec_bind (alloc.vec.Vec.push_spec v w (by scalar_tac))
    intro v' hv'
    apply WP.spec_bind (Usize.add_spec (x:=j) (y:=1#usize) (by have := words.property; scalar_tac))
    intro j' hj'
    have hnext : j'.val = j.val + 1 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨⟨by omega,?_⟩,by omega⟩
    rw [hv',hv,hnext,List.take_succ_eq_append_getElem hl,hw,List.append_assoc]
  next h =>
    have he : j.val = words.length := by scalar_tac
    simp only [WP.spec_ok]
    rw [hv,he,List.take_length]

def appendPost (out : alloc.vec.Vec U64) (words : Slice U64) (r : Bool × alloc.vec.Vec U64) : Prop :=
  (r.1 = true ↔ out.length + words.length ≤ 256) ∧
  (if r.1 then r.2.val = out.val ++ words.val else r.2.val = out.val)

theorem append_words_spec (out : alloc.vec.Vec U64) (words : Slice U64) :
    append_words out words ⦃ r => appendPost out words r ⦄ := by
  unfold append_words
  dsimp only
  split
  next h =>
    have hbad : 256 < out.length := by simpa using h
    simp only [WP.spec_ok,appendPost, Bool.false_eq_true, false_iff, ite_false]
    exact ⟨by omega,True.intro⟩
  next h =>
    have hbase : out.length ≤ 256 := by simpa using h
    apply WP.spec_bind (Usize.sub_spec (x:=256#usize) (y:=alloc.vec.Vec.len out) (by simpa using hbase))
    intro limit hlimit
    have hlim : limit.val = 256 - out.length := by simpa using hlimit.1
    split
    next h =>
      have hbad : limit.val < words.length := by simpa using h
      simp only [WP.spec_ok,appendPost, Bool.false_eq_true, false_iff, ite_false]
      exact ⟨by omega,True.intro⟩
    next h =>
      have hgood : words.length ≤ limit.val := by simpa using h
      have hc : out.length + words.length ≤ 256 := by omega
      apply WP.spec_bind (append_loop_spec out out words 0#usize (by simp) (by simp) hc)
      intro r hr
      simp [WP.spec_ok,appendPost,hc,hr]

def groupValid (tag : U64) (active : Bool) (n d : Nat) : Prop :=
  0 < n ∧ n ≤ 24 ∧ tag.val ≤ 1 ∧ (tag.val = 0 → n = 1) ∧
    d = (if active then n else 0)

theorem valid_group_spec (tag : U64) (active : Bool) (n d : Usize) :
    valid_group tag active n d ⦃ r => r = true ↔ groupValid tag active n.val d.val ⦄ := by
  unfold valid_group groupValid
  split <;> try (simp_all [WP.spec_ok] <;> scalar_tac)
  split <;> try (simp_all [WP.spec_ok] <;> scalar_tac)
  split <;> try (simp_all [WP.spec_ok] <;> scalar_tac)
  split <;> try (split <;> try (simp_all [WP.spec_ok] <;> scalar_tac))
  all_goals split <;> simp_all [WP.spec_ok] <;> scalar_tac

theorem activity_word_spec (active : Bool) :
    activity_word active ⦃ r => r = (if active then 1#u64 else 0#u64) ⦄ := by
  cases active <;> simp [activity_word, WP.spec_ok]

def groupFits (out : alloc.vec.Vec U64) (tag : U64) (active : Bool)
    (words direction : Slice U64) : Prop :=
  groupValid tag active words.length direction.length ∧
  out.length + 3 + words.length + direction.length ≤ 256

def groupCode (tag : U64) (active : Bool) (words direction : Slice U64) : List Nat :=
  [tag.val, words.length, if active then 1 else 0] ++
    words.val.map (·.val) ++ direction.val.map (·.val)

def groupPost (out : alloc.vec.Vec U64) (tag : U64) (active : Bool)
    (words direction : Slice U64) (r : Bool × alloc.vec.Vec U64) : Prop :=
  (r.1 = true ↔ groupFits out tag active words direction) ∧
  (if r.1 then r.2.val.map (·.val) = out.val.map (·.val) ++ groupCode tag active words direction
   else r.2.val = out.val)

theorem append_group_spec (out : alloc.vec.Vec U64) (tag : U64) (active : Bool)
    (words direction : Slice U64) :
    append_group out tag active words direction ⦃ r => groupPost out tag active words direction r ⦄ := by
  unfold append_group
  dsimp only
  apply WP.spec_bind (valid_group_spec tag active (Slice.len words) (Slice.len direction))
  intro valid hv
  split
  next h =>
    have hg : groupValid tag active words.length direction.length := by simpa using hv.mp h
    have hn := hg.2.1
    have hd : direction.length ≤ 24 := by
      have he := hg.2.2.2.2
      split at he <;> omega
    split
    next h =>
      have hbad : 256 < out.length := by simpa using h
      simp only [WP.spec_ok,groupPost,groupFits,Bool.false_eq_true,false_iff,ite_false]
      exact ⟨by omega,True.intro⟩
    next h =>
      have hbase : out.length ≤ 256 := by simpa using h
      apply WP.spec_bind (Usize.add_spec (x:=3#usize) (y:=Slice.len words) (by scalar_tac))
      intro t ht
      have ht' : t.val = 3 + words.length := by simpa using ht
      apply WP.spec_bind (Usize.add_spec (x:=t) (y:=Slice.len direction) (by scalar_tac))
      intro size hs
      have hs' : size.val = 3 + words.length + direction.length := by simpa [ht'] using hs
      apply WP.spec_bind (Usize.sub_spec (x:=256#usize) (y:=alloc.vec.Vec.len out) (by simpa using hbase))
      intro limit hl
      have hl' : limit.val = 256 - out.length := by simpa using hl.1
      split
      next h =>
        have hbad : limit.val < size.val := h
        simp only [WP.spec_ok,groupPost,groupFits,Bool.false_eq_true,false_iff,ite_false]
        exact ⟨by omega,True.intro⟩
      next h =>
        have hsize : size.val ≤ limit.val := by simpa using h
        have hc : out.length + 3 + words.length + direction.length ≤ 256 := by omega
        apply WP.spec_bind (alloc.vec.Vec.push_spec out tag (by scalar_tac))
        intro out1 h1
        have l1 : out1.length = out.length + 1 := by
          change out1.val.length = out.val.length + 1
          simp [h1]
        apply WP.spec_bind (UScalar.cast_inBounds_spec .U64 (Slice.len words) (by scalar_tac))
        intro width hw
        have hw' : width.val = words.length := by simpa using hw
        apply WP.spec_bind (alloc.vec.Vec.push_spec out1 width (by scalar_tac))
        intro out2 h2
        have l2 : out2.length = out.length + 2 := by
          change out2.val.length = out.val.length + 2
          simp [h2,h1]
        apply WP.spec_bind (activity_word_spec active)
        intro a ha
        apply WP.spec_bind (alloc.vec.Vec.push_spec out2 a (by scalar_tac))
        intro out3 h3
        have l3 : out3.length = out.length + 3 := by
          change out3.val.length = out.val.length + 3
          simp [h3,h2,h1]
        apply WP.spec_bind (append_words_spec out3 words)
        rintro ⟨first,out4⟩ h4
        have hf : first = true := h4.1.mpr (by omega)
        have h4' : out4.val = out3.val ++ words.val := by simpa [hf] using h4.2
        have l4 : out4.length = out.length + 3 + words.length := by
          change out4.val.length = out.val.length + 3 + words.val.length
          simp [h4',h3,h2,h1]; omega
        apply WP.spec_bind (append_words_spec out4 direction)
        rintro ⟨second,out5⟩ h5
        have hsec : second = true := h5.1.mpr (by omega)
        have h5' : out5.val = out4.val ++ direction.val := by simpa [hsec] using h5.2
        simp [hf,hsec,WP.spec_ok,groupPost,groupFits,hg,hc]
        rw [h5',h4',h3,h2,h1]
        simp [groupCode,List.append_assoc,hw',ha]
        cases active <;> rfl
  next h =>
    have hbad : ¬groupValid tag active words.length direction.length := by
      intro hg
      apply h
      exact hv.mpr (by simpa using hg)
    simp [WP.spec_ok,groupPost,groupFits,hbad]

open NativePacketCodecRefinement (GroupSpec readGroup read_group_complete)

def asGroup (tag : U64) (active : Bool) (words direction : Slice U64) : GroupSpec :=
  ⟨tag.val,words.val,active,direction.val⟩

theorem group_code_reference (tag : U64) (active : Bool) (words direction : Slice U64) :
    groupCode tag active words direction = (asGroup tag active words direction).code := rfl

theorem group_valid_reference (tag : U64) (active : Bool) (words direction : Slice U64)
    (h : groupValid tag active words.length direction.length) :
    (asGroup tag active words direction).valid = true ∧ (asGroup tag active words direction).words.length ≤ 24 := by
  obtain ⟨hp,hm,ht,hs,hd⟩ := h
  have htag : tag.val = 0 ∨ tag.val = 1 := by omega
  constructor
  · unfold asGroup GroupSpec.valid
    cases active <;> simp_all <;> omega
  · exact hm

/-- The suffix actually appended by Rust is accepted by the independent
    reference group decoder, with precisely the original lanes and activity. -/
theorem append_group_decode_spec (out : alloc.vec.Vec U64) (tag : U64) (active : Bool)
    (words direction : Slice U64) (tail : List Nat) :
    append_group out tag active words direction ⦃ r =>
      groupPost out tag active words direction r ∧
      (r.1 = true → readGroup ((r.2.val.map (·.val)).drop out.length ++ tail) =
        some (asGroup tag active words direction,tail)) ⦄ := by
  apply WP.spec_mono (append_group_spec out tag active words direction)
  intro r hr
  refine ⟨hr,?_⟩
  intro h
  have hc : r.2.val.map (·.val) = out.val.map (·.val) ++ groupCode tag active words direction := by
    simpa [h] using hr.2
  obtain ⟨hv,hm⟩ := group_valid_reference tag active words direction (hr.1.mp h).1
  rw [hc,group_code_reference]
  have he : out.length = (out.val.map (·.val)).length := by simp
  rw [he,List.drop_left]
  exact read_group_complete _ tail hv hm

end AxiomADResearch.NativeGroupWordsProof
