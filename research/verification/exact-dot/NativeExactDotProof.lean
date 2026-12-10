import ExactDot
import NativeExactSumProof
import NativeExactDotCalculus

namespace AxiomADResearch.NativeExactDotProof
open Aeneas Aeneas.Std Result ControlFlow native_guards exact_arithmetic exact_dot
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactArithmeticCalculus
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

abbrev Lanes := Slice DotLane
abbrev Pair := U64 × U64

instance : Inhabited DotLane := ⟨⟨0#u64,0#u64,0#u64,0#u64⟩⟩

abbrev lanePolicy (l : DotLane) := MulJetPolicy l.left l.right l.dleft l.dright

def stepPolicy (l : DotLane) (acc : Pair) : Option Pair → Prop :=
  RBind (lanePolicy l) (fun p =>
    RBind (AddJetPolicy acc.1 p.value acc.2 p.tangent) (fun z => Return (z.value,z.tangent)))

noncomputable def prefixPolicy (lanes : Lanes) : Nat → Option Pair → Prop
  | 0 => Return (0#u64,0#u64)
  | k+1 => RBind (prefixPolicy lanes k) (fun acc => stepPolicy lanes.val[k]! acc)

theorem step_functional (l : DotLane) (acc : Pair) : Functional (stepPolicy l acc) := by
  apply rbind_functional (mul_jet_functional _ _ _ _)
  intro p
  apply rbind_functional (add_jet_functional _ _ _ _)
  intro z
  exact return_functional _

theorem prefix_functional (lanes : Lanes) (k : Nat) : Functional (prefixPolicy lanes k) := by
  induction k with
  | zero => exact return_functional _
  | succ k ih => exact rbind_functional ih (fun acc => step_functional _ acc)

theorem prefix_failure_extend (lanes : Lanes) (k l : Nat) (h : k ≤ l)
    (hp : prefixPolicy lanes k none) : prefixPolicy lanes l none := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using hp
  | succ d ih =>
    change RBind (prefixPolicy lanes (k+d)) (fun acc => stepPolicy lanes.val[k+d]! acc) none
    exact ⟨none,ih (by omega),rfl⟩

/-- The actual extracted step refines the composed independent scalar policies. -/
theorem step_policy (l : DotLane) (acc : Pair) : exact_dot_step l acc ⦃ r => stepPolicy l acc r ⦄ := by
  unfold exact_dot_step stepPolicy
  apply WP.spec_bind (mul_policy_spec l.left l.right l.dleft l.dright)
  intro o ho
  cases o with
  | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
  | some p =>
    rcases acc with ⟨v,t⟩
    dsimp only
    refine WP.spec_mono (P₀ := RBind (AddJetPolicy v p.value t p.tangent) (fun z => Return (z.value,z.tangent))) ?_ ?_
    · apply WP.spec_bind (add_policy_spec v p.value t p.tangent)
      intro o' ho'
      cases o' with
      | none => exact (WP.spec_ok _).mpr ⟨none,ho',rfl⟩
      | some z => exact (WP.spec_ok _).mpr ⟨some z,ho',rfl⟩
    · intro r hr
      exact ⟨some p,ho,hr⟩

/-- Machine-index bounds, loop termination, and exact prefix admission. -/
theorem dot_jet_policy (lanes : Lanes) : exact_dot_jet lanes ⦃ r => prefixPolicy lanes lanes.length r ⦄ := by
  unfold exact_dot_jet exact_dot_jet_loop
  apply loop.spec_decr_nat (fun p : Usize × Pair => lanes.length-p.1.val)
    (fun p => p.1.val ≤ lanes.length ∧ prefixPolicy lanes p.1.val (some p.2))
    _ _ _ ?_ ?_
  · rintro ⟨i,acc⟩ hi
    dsimp only at hi ⊢
    unfold exact_dot_jet_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < lanes.length := h
      apply WP.spec_bind (Slice.index_usize_spec lanes i hb)
      intro lane hl
      have he : lanes.val[i.val]! = lane := by rw [getElem!_pos lanes.val i.val hb,hl]
      apply WP.spec_bind (step_policy lane acc)
      intro r hr
      rw [← he] at hr
      cases r with
      | none =>
        apply (WP.spec_ok _).mpr
        exact prefix_failure_extend lanes (i.val+1) lanes.length (by omega) ⟨some acc,hi.2,hr⟩
      | some z =>
        have hm : i.val+(1#usize).val ≤ Usize.max := by have := lanes.property; scalar_tac
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) hm)
        intro j hj
        have hj' : j.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [hj']
        exact ⟨some acc,hi.2,hr⟩
    next h =>
      have hn : lanes.length ≤ i.val := by scalar_tac
      have he : i.val=lanes.length := by omega
      apply (WP.spec_ok _).mpr
      simpa only [← he] using hi.2
  · exact ⟨by simp, rfl⟩

noncomputable def qword (w : U64) : ℚ := (wordDecode w).getD 0
noncomputable def laneValue (l : DotLane) : ℚ := qword l.left * qword l.right
noncomputable def laneTangent (l : DotLane) : ℚ := qword l.dleft * qword l.right + qword l.left * qword l.dright

def laneFinite (l : DotLane) : Prop := ∃ x y dx dy : ℚ,
  wordDecode l.left = some x ∧ wordDecode l.right = some y ∧
  wordDecode l.dleft = some dx ∧ wordDecode l.dright = some dy

/-- Accepted local multiplication produces the mathematical lane and both
    independent gradient and HVP coordinates. -/
theorem lane_value (l : DotLane) (p : BinaryJet) (hp : lanePolicy l (some p)) :
    laneFinite l ∧ wordDecode p.value = some (laneValue l) ∧
    wordDecode p.tangent = some (laneTangent l) ∧
    wordDecode p.gradient_a = some (qword l.right) ∧
    wordDecode p.gradient_b = some (qword l.left) ∧
    wordDecode p.hvp_a = some (qword l.dright) ∧
    wordDecode p.hvp_b = some (qword l.dleft) := by
  obtain ⟨x,y,dx,dy,hx,hy,hdx,hdy,_,hr,_⟩ :=
    (mul_complete_refinement l.left l.right l.dleft l.dright).2.2.2 _ hp p rfl
  refine ⟨⟨x,y,dx,dy,hx,hy,hdx,hdy⟩,?_⟩
  simpa [BinaryResult,mulModel,laneValue,laneTangent,qword,hx,hy,hdx,hdy] using hr

theorem step_value (l : DotLane) (acc z : Pair) (v t : ℚ)
    (hv : wordDecode acc.1 = some v) (ht : wordDecode acc.2 = some t)
    (hp : stepPolicy l acc (some z)) :
    (∃ p, lanePolicy l (some p)) ∧
    wordDecode z.1 = some (v + laneValue l) ∧ wordDecode z.2 = some (t + laneTangent l) := by
  obtain ⟨o,ho,hr⟩ := hp
  cases o with
  | none => contradiction
  | some p =>
    obtain ⟨o',ho',hr'⟩ := hr
    cases o' with
    | none => contradiction
    | some j =>
      have he : z = (j.value,j.tangent) := Option.some.inj hr'
      subst z
      obtain ⟨_,hval,htan,_⟩ := lane_value l p ho
      obtain ⟨a,b,da,db,ha,hb,hda,hdb,_,hres,_⟩ :=
        (add_complete_refinement acc.1 p.value acc.2 p.tangent).2.2.2 _ ho' j rfl
      rw [hv] at ha
      rw [hval] at hb
      rw [ht] at hda
      rw [htan] at hdb
      cases Option.some.inj ha
      cases Option.some.inj hb
      cases Option.some.inj hda
      cases Option.some.inj hdb
      exact ⟨⟨p,ho⟩,hres.1,hres.2.1⟩

noncomputable def prefixValue (lanes : Lanes) (k : Nat) : ℚ := ∑ i : Fin k, laneValue lanes.val[i.val]!
noncomputable def prefixTangent (lanes : Lanes) (k : Nat) : ℚ := ∑ i : Fin k, laneTangent lanes.val[i.val]!

theorem prefix_value (lanes : Lanes) (k : Nat) (z : Pair)
    (hp : prefixPolicy lanes k (some z)) :
    (∀ i < k, ∃ p, lanePolicy lanes.val[i]! (some p)) ∧
    wordDecode z.1 = some (prefixValue lanes k) ∧
    wordDecode z.2 = some (prefixTangent lanes k) := by
  induction k generalizing z with
  | zero =>
    have he : z = (0#u64,0#u64) := Option.some.inj hp
    subst z
    simp [prefixValue,prefixTangent,decode_zero]
  | succ k ih =>
    obtain ⟨o,ho,hr⟩ := hp
    cases o with
    | none => contradiction
    | some acc =>
      obtain ⟨hl,hv,ht⟩ := ih acc ho
      obtain ⟨hp',hv',ht'⟩ := step_value lanes.val[k]! acc z _ _ hv ht hr
      refine ⟨?_,?_,?_⟩
      · intro i hi
        by_cases he : i=k
        · subst i; exact hp'
        · exact hl i (by omega)
      · simpa only [prefixValue,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last] using hv'
      · simpa only [prefixTangent,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last] using ht'

def coordPolicy (lanes : Lanes) (i : Usize) (r : Option BinaryJet) : Prop :=
  if i.val < lanes.length then lanePolicy lanes.val[i.val]! r else r=none

theorem coord_functional (lanes : Lanes) (i : Usize) : Functional (coordPolicy lanes i) := by
  unfold coordPolicy
  split
  · exact mul_jet_functional _ _ _ _
  · intro r s hr hs
    exact hr.trans hs.symm

theorem coordinate_policy (lanes : Lanes) (i : Usize) :
    exact_dot_coordinate lanes i ⦃ r => coordPolicy lanes i r ⦄ := by
  unfold exact_dot_coordinate
  dsimp only
  split
  next h =>
    have hn : ¬ i.val < lanes.length := by scalar_tac
    simp [WP.spec_ok,coordPolicy,hn]
  next h =>
    have hb : i.val < lanes.length := by scalar_tac
    simp only [coordPolicy,ite_eq_left hb]
    apply WP.spec_bind (Slice.index_usize_spec lanes i hb)
    intro lane hl
    have he : lanes.val[i.val]! = lane := by rw [getElem!_pos lanes.val i.val hb,hl]
    rw [he]
    exact mul_policy_spec _ _ _ _

noncomputable def decodedReal (lanes : Lanes) (k : Nat) (field : DotLane → U64) : Fin k → ℝ :=
  fun i => (qword (field lanes.val[i.val]!) : ℚ)

/-- Independent finite real sums agree with both rational prefix models. -/
theorem decoded_real_value (lanes : Lanes) (k : Nat) :
    (prefixValue lanes k : ℝ) = NativeExactDotCalculus.model
      (decodedReal lanes k DotLane.left) (decodedReal lanes k DotLane.right) := by
  simp [prefixValue,laneValue,decodedReal,NativeExactDotCalculus.model,Rat.cast_sum]

theorem decoded_real_tangent (lanes : Lanes) (k : Nat) :
    (prefixTangent lanes k : ℝ) = NativeExactDotCalculus.tangent
      (decodedReal lanes k DotLane.left) (decodedReal lanes k DotLane.right)
      (decodedReal lanes k DotLane.dleft) (decodedReal lanes k DotLane.dright) := by
  simp [prefixTangent,laneTangent,decodedReal,NativeExactDotCalculus.tangent,Rat.cast_sum]

/-- Coordinate correctness relative to the dot model, whenever the local
    query is admitted. A successful whole dot establishes all lanes finite. -/
def coordPost (lanes : Lanes) (i : Usize) (r : Option BinaryJet) : Prop :=
  ∀ j, r=some j → ∃ hi : i.val < lanes.length,
    laneFinite lanes.val[i.val]! ∧
    wordDecode j.value = some (laneValue lanes.val[i.val]!) ∧
    wordDecode j.tangent = some (laneTangent lanes.val[i.val]!) ∧
    ∃ ga gb ha hb : ℚ,
      wordDecode j.gradient_a = some ga ∧ wordDecode j.gradient_b = some gb ∧
      wordDecode j.hvp_a = some ha ∧ wordDecode j.hvp_b = some hb ∧
      HasDerivAt (fun t : ℝ => NativeExactDotCalculus.model
        (fun k => decodedReal lanes lanes.length DotLane.left k + t*(if k=(⟨i.val,hi⟩ : Fin lanes.length) then 1 else 0))
        (decodedReal lanes lanes.length DotLane.right)) (ga:ℝ) 0 ∧
      HasDerivAt (fun t : ℝ => NativeExactDotCalculus.model
        (decodedReal lanes lanes.length DotLane.left)
        (fun k => decodedReal lanes lanes.length DotLane.right k + t*(if k=(⟨i.val,hi⟩ : Fin lanes.length) then 1 else 0))) (gb:ℝ) 0 ∧
      HasDerivAt (fun t : ℝ => NativeExactDotCalculus.gradientLeft
        (fun k => decodedReal lanes lanes.length DotLane.left k + t*decodedReal lanes lanes.length DotLane.dleft k)
        (fun k => decodedReal lanes lanes.length DotLane.right k + t*decodedReal lanes lanes.length DotLane.dright k)
        (⟨i.val,hi⟩ : Fin lanes.length)) (ha:ℝ) 0 ∧
      HasDerivAt (fun t : ℝ => NativeExactDotCalculus.gradientRight
        (fun k => decodedReal lanes lanes.length DotLane.left k + t*decodedReal lanes lanes.length DotLane.dleft k)
        (fun k => decodedReal lanes lanes.length DotLane.right k + t*decodedReal lanes lanes.length DotLane.dright k)
        (⟨i.val,hi⟩ : Fin lanes.length)) (hb:ℝ) 0

theorem coordinate_value (lanes : Lanes) (i : Usize) (r : Option BinaryJet)
    (hp : coordPolicy lanes i r) : coordPost lanes i r := by
  intro j hj
  subst r
  unfold coordPolicy at hp
  split at hp
  next h =>
    obtain ⟨hf,hv,ht,hga,hgb,hha,hhb⟩ := lane_value lanes.val[i.val]! j hp
    refine ⟨h,hf,hv,ht,_,_,_,_,hga,hgb,hha,hhb,?_,?_,?_,?_⟩
    · simpa [NativeExactDotCalculus.gradientLeft,decodedReal] using NativeExactDotCalculus.model_partial_left
        (decodedReal lanes lanes.length DotLane.left) (decodedReal lanes lanes.length DotLane.right) (⟨i.val,h⟩ : Fin lanes.length)
    · simpa [NativeExactDotCalculus.gradientRight,decodedReal] using NativeExactDotCalculus.model_partial_right
        (decodedReal lanes lanes.length DotLane.left) (decodedReal lanes lanes.length DotLane.right) (⟨i.val,h⟩ : Fin lanes.length)
    · simpa [decodedReal] using NativeExactDotCalculus.model_hvp_left
        (decodedReal lanes lanes.length DotLane.left) (decodedReal lanes lanes.length DotLane.right)
        (decodedReal lanes lanes.length DotLane.dleft) (decodedReal lanes lanes.length DotLane.dright) (⟨i.val,h⟩ : Fin lanes.length) 0
    · simpa [decodedReal] using NativeExactDotCalculus.model_hvp_right
        (decodedReal lanes lanes.length DotLane.left) (decodedReal lanes lanes.length DotLane.right)
        (decodedReal lanes lanes.length DotLane.dleft) (decodedReal lanes lanes.length DotLane.dright) (⟨i.val,h⟩ : Fin lanes.length) 0
  next h => contradiction

theorem coordinate_complete (lanes : Lanes) (i : Usize) :
    CompletePolicyRefinement (exact_dot_coordinate lanes i) (coordPolicy lanes i) (coordPost lanes i) := by
  apply complete_policy_refinement _ (coord_functional lanes i)
  apply WP.spec_mono (coordinate_policy lanes i)
  intro r hr
  exact ⟨hr,coordinate_value lanes i r hr⟩

def dotPost (lanes : Lanes) (r : Option Pair) : Prop :=
  ∀ z, r=some z →
    (∀ i < lanes.length, laneFinite lanes.val[i]!) ∧
    wordDecode z.1 = some (prefixValue lanes lanes.length) ∧
    wordDecode z.2 = some (prefixTangent lanes lanes.length) ∧
    (prefixValue lanes lanes.length : ℝ) = NativeExactDotCalculus.model
      (decodedReal lanes lanes.length DotLane.left) (decodedReal lanes lanes.length DotLane.right) ∧
    HasDerivAt (fun t : ℝ => NativeExactDotCalculus.model
      (fun i => decodedReal lanes lanes.length DotLane.left i + t*decodedReal lanes lanes.length DotLane.dleft i)
      (fun i => decodedReal lanes lanes.length DotLane.right i + t*decodedReal lanes lanes.length DotLane.dright i))
      (prefixTangent lanes lanes.length : ℝ) 0 ∧
    (∀ i : Usize, i.val < lanes.length → ∃ j, exact_dot_coordinate lanes i = ok (some j) ∧ coordPost lanes i (some j))

theorem dot_policy_value (lanes : Lanes) (r : Option Pair) (hp : prefixPolicy lanes lanes.length r) :
    dotPost lanes r := by
  intro z hz
  subst r
  obtain ⟨hl,hv,ht⟩ := prefix_value lanes lanes.length z hp
  refine ⟨?_,hv,ht,decoded_real_value lanes lanes.length,?_,?_⟩
  · intro i hi
    obtain ⟨p,hp'⟩ := hl i hi
    exact (lane_value lanes.val[i]! p hp').1
  · rw [decoded_real_tangent]
    exact NativeExactDotCalculus.model_jvp _ _ _ _
  · intro i hi
    obtain ⟨p,hp'⟩ := hl i.val hi
    have hc : coordPolicy lanes i (some p) := by simpa only [coordPolicy,ite_eq_left hi] using hp'
    exact ⟨p,((coordinate_complete lanes i).2.1 _).mpr hc,coordinate_value lanes i _ hc⟩

/-- Actual Rust dot fold, including total unique admission/rejection, exact
    value/JVP and availability of every admitted gradient/HVP coordinate. -/
theorem dot_jet_complete (lanes : Lanes) :
    CompletePolicyRefinement (exact_dot_jet lanes) (prefixPolicy lanes lanes.length) (dotPost lanes) := by
  apply complete_policy_refinement _ (prefix_functional lanes lanes.length)
  apply WP.spec_mono (dot_jet_policy lanes)
  intro r hr
  exact ⟨hr,dot_policy_value lanes r hr⟩

end AxiomADResearch.NativeExactDotProof
