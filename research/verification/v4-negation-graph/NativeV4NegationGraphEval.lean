import NativeV4NegationProjection

namespace AxiomADResearch.NativeV4NegationGraphEval
open Aeneas Aeneas.Std Result ControlFlow native_guards v4_negation_graph
open NativeV4NegationGraphPlan NativeV4NegationProjection NativeV4NegationNode
open NativeNegateWord
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Words := Slice U64

def finiteWords (words : Words) : Prop := ∀ i < words.length, finite words.val[i]!

theorem finite_words_spec (words : Words) : finite_words words ⦃ r => r=true ↔ finiteWords words ⦄ := by
  unfold finite_words finite_words_loop
  apply loop.spec_decr_nat (fun i : Usize => words.length-i.val)
    (fun i => i.val ≤ words.length ∧ ∀ j < i.val, finite words.val[j]!)
    _ _ _ ?_ ⟨by simp,by simp⟩
  intro i hi
  unfold finite_words_loop.body
  dsimp only
  split
  next h =>
    have hb : i.val < words.length := h
    apply WP.spec_bind (Slice.index_usize_spec words i hb)
    intro w hw
    have he : words.val[i.val]! = w := by rw [getElem!_pos words.val i.val hb,hw]
    apply WP.spec_bind (NativeBinary64Refinement.finite_decode w)
    intro f hf
    split
    next ht =>
      have hfin : finite words.val[i.val]! := by rw [he]; simpa [finite,wordDecode,← hf] using ht
      have hm : i.val+(1#usize).val ≤ Usize.max := by have := words.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) hm)
      intro k hk
      have hk' : k.val=i.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      refine ⟨⟨by omega,?_⟩,by omega⟩
      intro j hj
      by_cases h : j=i.val
      · simpa [h] using hfin
      · exact hi.2 j (by omega)
    next hf' =>
      have hn : ¬ finite words.val[i.val]! := by rw [he]; simpa [finite,wordDecode,← hf] using hf'
      apply (WP.spec_ok _).mpr
      constructor
      · intro h; contradiction
      · intro ha; exact False.elim (hn (ha _ hb))
  next h =>
    have hn : words.length ≤ i.val := by scalar_tac
    apply (WP.spec_ok _).mpr
    simp only [true_iff,finiteWords]
    intro j hj; exact hi.2 j (by omega)

def leafWord (p : NegationPlan) (words : Words) : Option U64 :=
  match p.origin.leaf with
  | .Input i => words.val[i.val]?
  | .Literal w => some w

def directionWord (p : NegationPlan) (d : Words) : Option U64 :=
  match p.coordinate with
  | none => some 0#u64
  | some i => d.val[i.val]?

def inputValid (p : NegationPlan) (words : Words) : Prop :=
  words.length = p.input_count.val ∧ finiteWords words

def directionValid (p : NegationPlan) (d : Option Words) : Prop :=
  match d with
  | none => True
  | some w => w.length = p.active_count.val ∧ finiteWords w

noncomputable def expectedValue (p : NegationPlan) (words : Words) : Option U64 := by
  classical exact if inputValid p words then leafWord p words else none

noncomputable def expectedTangent (p : NegationPlan) (d : Option Words) : Option U64 := by
  classical exact if directionValid p d then
    match d with | none => some 0#u64 | some w => directionWord p w
    else none

theorem read_value_spec (p : NegationPlan) (words : Words) :
    read_value p words ⦃ r => r=expectedValue p words ⦄ := by
  classical
  unfold read_value
  dsimp only
  split
  next h =>
    have hn : words.length ≠ p.input_count.val := by scalar_tac
    simp [WP.spec_ok,expectedValue,inputValid,hn]
  next h =>
    have he : words.length = p.input_count.val := by scalar_tac
    apply WP.spec_bind (finite_words_spec words)
    intro b hb
    split
    next ht =>
      have hv : inputValid p words := ⟨he,hb.mp ht⟩
      rw [expectedValue,ite_eq_left hv]
      cases hl : p.origin.leaf with
      | Literal w => simp [WP.spec_ok,leafWord,hl]
      | Input i =>
        dsimp only
        split
        next hn =>
          have hge : words.length ≤ i.val := by scalar_tac
          simp [WP.spec_ok,leafWord,hl,List.getElem?_eq_none hge]
        next hn =>
          have hlt : i.val < words.length := by scalar_tac
          apply WP.spec_bind (Slice.index_usize_spec words i hlt)
          intro w hw
          simp [WP.spec_ok,leafWord,hl,List.getElem?_eq_getElem hlt,hw]
    next hf =>
      have hn : ¬ inputValid p words := fun hv => hf (hb.mpr hv.2)
      simp [WP.spec_ok,expectedValue,hn]

theorem read_tangent_spec (p : NegationPlan) (direction : Option Words) :
    read_tangent p direction ⦃ r => r=expectedTangent p direction ⦄ := by
  classical
  unfold read_tangent
  cases direction with
  | none => simp [WP.spec_ok,expectedTangent,directionValid]
  | some d =>
    dsimp only
    split
    next h =>
      have hn : d.length ≠ p.active_count.val := by scalar_tac
      simp [WP.spec_ok,expectedTangent,directionValid,hn]
    next h =>
      have he : d.length = p.active_count.val := by scalar_tac
      apply WP.spec_bind (finite_words_spec d)
      intro b hb
      split
      next ht =>
        have hv : directionValid p (some d) := ⟨he,hb.mp ht⟩
        rw [expectedTangent,ite_eq_left hv]
        cases hc : p.coordinate with
        | none => simp [WP.spec_ok,directionWord,hc]
        | some i =>
          dsimp only
          split
          next hn =>
            have hge : d.length ≤ i.val := by scalar_tac
            simp [WP.spec_ok,directionWord,hc,List.getElem?_eq_none hge]
          next hn =>
            have hlt : i.val < d.length := by scalar_tac
            apply WP.spec_bind (Slice.index_usize_spec d i hlt)
            intro w hw
            simp [WP.spec_ok,directionWord,hc,List.getElem?_eq_getElem hlt,hw]
      next hf =>
        have hn : ¬ directionValid p (some d) := fun hv => hf (hb.mpr hv.2)
        simp [WP.spec_ok,expectedTangent,hn]

def factor (odd : Bool) : ℚ := if odd then -1 else 1

def flipIf (odd : Bool) (w : U64) : Nat := if odd then flipped w.val else w.val

def resultPost (p : NegationPlan) (v t : U64) (r : NegationResult) : Prop :=
  r.value.val=flipIf p.origin.odd v ∧ r.tangent.val=flipIf p.origin.odd t ∧
  r.active_count=p.active_count ∧ r.coordinate=p.coordinate ∧
  r.score.val=(if p.origin.odd then 13830554455654793216 else 4607182418800017408) ∧
  wordDecode r.value=(wordDecode v).map (fun x => factor p.origin.odd*x) ∧
  wordDecode r.tangent=(wordDecode t).map (fun x => factor p.origin.odd*x) ∧
  wordDecode r.score=some (factor p.origin.odd)

theorem finish_spec (p : NegationPlan) (v t : U64) :
    finish p v t ⦃ r => resultPost p v t r ⦄ := by
  unfold finish
  split
  next h =>
    apply WP.spec_bind (negate_word_both v)
    intro a ha
    apply WP.spec_bind (negate_word_both t)
    intro b hb
    simp [WP.spec_ok,resultPost,flipIf,factor,h,ha.1,hb.1,ha.2,hb.2,decode_minus_one]
  next h =>
    simp [WP.spec_ok,resultPost,flipIf,factor,h,decode_one]

def evalPost (p : NegationPlan) (words : Words) (d : Option Words) (r : Option NegationResult) : Prop :=
  match expectedValue p words, expectedTangent p d with
  | some v,some t => ∃ q, r=some q ∧ resultPost p v t q
  | _,_ => r=none

theorem evaluate_spec (p : NegationPlan) (words : Words) (d : Option Words) :
    evaluate p words d ⦃ r => evalPost p words d r ⦄ := by
  unfold evaluate
  apply WP.spec_bind (read_value_spec p words)
  intro v hv
  cases v with
  | none => simp [WP.spec_ok,evalPost,← hv]
  | some v =>
    dsimp only
    apply WP.spec_bind (read_tangent_spec p d)
    intro t ht
    cases t with
    | none => simp [WP.spec_ok,evalPost,← hv,← ht]
    | some t =>
      dsimp only
      apply WP.spec_bind (finish_spec p v t)
      intro r hr
      exact (WP.spec_ok _).mpr (by simp [evalPost,← hv,← ht,hr])

theorem gradient_word_spec (r : NegationResult) (i : Usize) :
    NegationResult.gradient_word r i ⦃ w => w = if i.val < r.active_count.val then
      some (if r.coordinate=some i then r.score else 0#u64) else none ⦄ := by
  unfold NegationResult.gradient_word
  split
  next h =>
    have hn : ¬ i.val < r.active_count.val := by scalar_tac
    simp [WP.spec_ok,hn]
  next h =>
    have hn : i.val < r.active_count.val := by scalar_tac
    cases hc : r.coordinate with
    | none => simp [WP.spec_ok,hn]
    | some j => by_cases he : j=i <;> simp [WP.spec_ok,hn,he]

theorem hvp_word_spec (r : NegationResult) (i : Usize) :
    NegationResult.hvp_word r i ⦃ w => w=if i.val<r.active_count.val then some 0#u64 else none ⦄ := by
  unfold NegationResult.hvp_word
  split
  next h => have hn : i.val<r.active_count.val := h; simp [WP.spec_ok,hn]
  next h => have hn : ¬ i.val<r.active_count.val := h; simp [WP.spec_ok,hn]

end AxiomADResearch.NativeV4NegationGraphEval
