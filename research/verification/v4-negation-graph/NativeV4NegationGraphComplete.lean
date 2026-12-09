import NativeV4NegationGraphReal

namespace AxiomADResearch.NativeV4NegationGraphComplete
open Aeneas Aeneas.Std Result native_guards v4_negation_graph
open NativeV4NegationGraphPlan NativeV4NegationProjection NativeV4NegationGraphEval
open NativeV4NegationGraphReal NativeV4NegationNode
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Independent public request admission, including all unused words. -/
def requestValid (a : Slice Bool) (words : Words) (d : Option Words) : Prop :=
  words.length=a.length ∧ finiteWords words ∧
  match d with
  | none => True
  | some ds => ds.length=countPrefix a a.length ∧ finiteWords ds

theorem request_plan_valid (a : Slice Bool) (ops : Ops) (output : Usize) (p : NegationPlan)
    (h : planMatches a ops output p) (words : Words) (d : Option Words) :
    requestValid a words d ↔ inputValid p words ∧ directionValid p d := by
  cases d <;> simp [requestValid,inputValid,directionValid,h.2.1,h.2.2.1,and_assoc]

def baseInput (words : Words) (i : Usize) : ℝ := realWord words.val[i.val]!
def baseDirection (d : Option Words) (j : Nat) : ℝ :=
  match d with
  | none => 0
  | some w => realWord w.val[j]!

theorem expected_value_real (a : Slice Bool) (ops : Ops) (output : Usize) (p : NegationPlan)
    (h : planMatches a ops output p) (words : Words) (hv : inputValid p words) :
    ∃ v, expectedValue p words=some v ∧ finite v ∧ realWord v=leafReal p.origin (baseInput words) := by
  classical
  have hleaf := resolves_leaf_valid (Slice.len a) ops output false p.origin h.1
  rw [expectedValue,ite_eq_left hv]
  cases he : p.origin.leaf with
  | Literal w => exact ⟨w,by simp [leafWord,he],by simpa [he] using hleaf,by simp [leafReal,he]⟩
  | Input i =>
    have hb : i.val < words.length := by
      have hh : i.val < a.length := by simpa [he] using hleaf
      have hlen := h.2.1
      have hwlen := hv.1
      omega
    refine ⟨words.val[i.val]!,?_,hv.2 _ hb,?_⟩
    · simp [leafWord,he,List.getElem?_eq_getElem hb,getElem!_pos words.val i.val hb]
    · simp [leafReal,he,baseInput]

theorem expected_tangent_real (a : Slice Bool) (ops : Ops) (output : Usize) (p : NegationPlan)
    (h : planMatches a ops output p) (d : Option Words) (hv : directionValid p d) :
    ∃ t, expectedTangent p d=some t ∧ finite t ∧ realWord t=selectedDelta p (baseDirection d) := by
  classical
  rw [expectedTangent.eq_def,ite_eq_left hv]
  have hz : finite 0#u64 := by simp [finite,decode_pos_zero]
  cases d with
  | none =>
    refine ⟨0#u64,rfl,hz,?_⟩
    cases hc : p.coordinate <;> simp [realWord,decode_pos_zero,selectedDelta,baseDirection,hc]
  | some d =>
    cases hc : p.coordinate with
    | none => exact ⟨0#u64,by simp [directionWord,hc],hz,by simp [realWord,decode_pos_zero,selectedDelta,hc]⟩
    | some j =>
      have hr : coordinatePrefix a (selectedInput p.origin) a.length = some j.val := by
        simpa [hc] using h.2.2.2.symm
      have hj := selected_coordinate_bound a (selectedInput p.origin) j.val hr
      have hb : j.val < d.length := by
        change d.length=p.active_count.val ∧ finiteWords d at hv
        have hcount := h.2.2.1
        omega
      refine ⟨d.val[j.val]!,?_,hv.2 _ hb,?_⟩
      · simp [directionWord,hc,List.getElem?_eq_getElem hb,getElem!_pos d.val j.val hb]
      · simp [selectedDelta,hc,baseDirection]

theorem result_real_value (p : NegationPlan) (v t : U64) (r : NegationResult)
    (h : resultPost p v t r) (hv : finite v) (ht : finite t) :
    finite r.value ∧ finite r.tangent ∧ finite r.score ∧
    realWord r.value = realFactor p.origin.odd * realWord v ∧
    realWord r.tangent = realFactor p.origin.odd * realWord t ∧
    realWord r.score = realFactor p.origin.odd := by
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ht
  have hval := h.2.2.2.2.2.1
  have htan := h.2.2.2.2.2.2.1
  have hs := h.2.2.2.2.2.2.2
  rw [hq] at hval; rw [hz] at htan
  simp [finite,hval,htan,hs,realWord,hq,hz,Rat.cast_mul,factor_cast]

theorem getter_gradient_real (p : NegationPlan) (r : NegationResult) (x : Usize → ℝ)
    (i : Usize) (delta : Nat → ℝ) (hc : r.coordinate=p.coordinate)
    (hn : r.active_count=p.active_count) (hf : finite r.score)
    (hs : realWord r.score=realFactor p.origin.odd) :
    NegationResult.gradient_word r i ⦃ w =>
      if i.val < p.active_count.val then ∃ u, w=some u ∧ finite u ∧ realWord u=partialDeriv p x delta i.val
      else w=none ⦄ := by
  apply WP.spec_mono (gradient_word_spec r i)
  intro w hw
  rw [hn,hc] at hw
  by_cases hb : i.val < p.active_count.val
  · rw [ite_eq_left hb] at hw ⊢
    rw [graph_partial]
    by_cases he : p.coordinate=some i
    · rw [ite_eq_left he] at hw
      exact ⟨r.score,hw,hf,by simpa [he] using hs⟩
    · have hne : p.coordinate.map (fun v => v.val) ≠ some i.val := by
        intro h
        cases h' : p.coordinate with
        | none => simp [h'] at h
        | some j =>
          have hj : j.val=i.val := by simpa [h'] using h
          exact he (by rw [h']; congr; scalar_tac)
      rw [ite_eq_right he] at hw
      exact ⟨0#u64,hw,by simp [finite,decode_pos_zero],by simp [hne,realWord,decode_pos_zero]⟩
  · simpa [hb] using hw

theorem getter_hvp_real (p : NegationPlan) (r : NegationResult) (x : Usize → ℝ)
    (i : Usize) (delta direction : Nat → ℝ) (hn : r.active_count=p.active_count) :
    NegationResult.hvp_word r i ⦃ w =>
      if i.val < p.active_count.val then ∃ u, w=some u ∧ finite u ∧ realWord u=hvp p x delta direction i.val
      else w=none ⦄ := by
  apply WP.spec_mono (hvp_word_spec r i)
  intro w hw
  rw [hn] at hw
  by_cases hb : i.val < p.active_count.val
  · rw [ite_eq_left hb] at hw ⊢
    exact ⟨0#u64,hw,by simp [finite,decode_pos_zero],by simp [realWord,decode_pos_zero,graph_hvp]⟩
  · simpa [hb] using hw

/-- Complete exact mathematical result, with no error-radius or receipt
    premise. The gradient and HVP are exposed as the actual indexed getters.
    The independent graph value relation holds for every perturbation. -/
def completeResult (a : Slice Bool) (ops : Ops) (output : Usize) (p : NegationPlan)
    (words : Words) (d : Option Words) (r : NegationResult) : Prop :=
  planMatches a ops output p ∧ r.active_count.val=countPrefix a a.length ∧
  finite r.value ∧ finite r.tangent ∧
  (∀ delta, GraphValue (Slice.len a) ops (perturbed a (baseInput words) delta) output
    (graphModel p (baseInput words) delta)) ∧
  realWord r.value=graphModel p (baseInput words) (fun _ => 0) ∧
  realWord r.tangent=jvp p (baseInput words) (fun _ => 0) (baseDirection d) ∧
  (∀ i : Usize, NegationResult.gradient_word r i ⦃ w =>
    if i.val < countPrefix a a.length then ∃ u, w=some u ∧ finite u ∧
      realWord u=partialDeriv p (baseInput words) (fun _ => 0) i.val else w=none ⦄) ∧
  (∀ i : Usize, NegationResult.hvp_word r i ⦃ w =>
    if i.val < countPrefix a a.length then ∃ u, w=some u ∧ finite u ∧
      realWord u=hvp p (baseInput words) (fun _ => 0) (baseDirection d) i.val else w=none ⦄)

theorem complete_result_of_post (a : Slice Bool) (ops : Ops) (output : Usize) (p : NegationPlan)
    (hp : planMatches a ops output p) (words : Words) (d : Option Words) (v t : U64)
    (hv : finite v) (ht : finite t) (hvr : realWord v=leafReal p.origin (baseInput words))
    (htr : realWord t=selectedDelta p (baseDirection d)) (r : NegationResult) (hr : resultPost p v t r) :
    completeResult a ops output p words d r := by
  obtain ⟨hfv,hft,hfs,hv',ht',hs'⟩ := result_real_value p v t r hr hv ht
  have hn := hr.2.2.1
  have hc := hr.2.2.2.1
  refine ⟨hp,by rw [hn,hp.2.2.1],hfv,hft,plan_graph_model a ops output p hp (baseInput words),?_,?_,?_,?_⟩
  · rw [hv',hvr,graphModel]
    cases he : p.coordinate <;> simp [selectedDelta,he]
  · rw [ht',htr,graph_jvp]
  · intro i
    simpa only [hp.2.2.1] using getter_gradient_real p r (baseInput words) i (fun _ => 0) hc hn hfs hs'
  · intro i
    simpa only [hp.2.2.1] using getter_hvp_real p r (baseInput words) i (fun _ => 0) (baseDirection d) hn

def completePost (a : Slice Bool) (ops : Ops) (output : Usize) (words : Words)
    (d : Option Words) (r : Option NegationResult) : Prop :=
  match r with
  | none => ¬ (valid (Slice.len a) ops output ∧ requestValid a words d)
  | some r => valid (Slice.len a) ops output ∧ requestValid a words d ∧
      ∃ p, completeResult a ops output p words d r

/-- The actual public one-shot raw-word function. This is total over all raw
    descriptors and words, with exact admission and zero numerical error. -/
theorem evaluate_graph_refinement (a : Slice Bool) (ops : Ops) (output : Usize) (words : Words)
    (d : Option Words) : evaluate_graph a ops output words d ⦃ r => completePost a ops output words d r ⦄ := by
  classical
  unfold evaluate_graph
  apply WP.spec_bind (prepare_spec a ops output)
  intro p hp
  cases p with
  | none => exact (WP.spec_ok _).mpr (fun h => hp h.1)
  | some p =>
    obtain ⟨hg,hp⟩ := hp
    dsimp only
    apply WP.spec_mono (evaluate_spec p words d)
    intro r hr
    by_cases hreq : requestValid a words d
    · obtain ⟨hi,hd⟩ := (request_plan_valid a ops output p hp words d).mp hreq
      obtain ⟨v,hv,hfv,hvr⟩ := expected_value_real a ops output p hp words hi
      obtain ⟨t,ht,hft,htr⟩ := expected_tangent_real a ops output p hp d hd
      rw [evalPost,hv,ht] at hr
      obtain ⟨q,rfl,hq⟩ := hr
      exact ⟨hg,hreq,p,complete_result_of_post a ops output p hp words d v t hfv hft hvr htr q hq⟩
    · have hn := fun h => hreq ((request_plan_valid a ops output p hp words d).mpr h)
      by_cases hi : inputValid p words
      · have hd : ¬ directionValid p d := fun h => hn ⟨hi,h⟩
        obtain ⟨v,hv,_,_⟩ := expected_value_real a ops output p hp words hi
        rw [evalPost,hv,expectedTangent.eq_def,ite_eq_right hd] at hr
        subst r
        exact fun h => hreq h.2
      · rw [evalPost,expectedValue,ite_eq_right hi] at hr
        subst r
        exact fun h => hreq h.2

end AxiomADResearch.NativeV4NegationGraphComplete
