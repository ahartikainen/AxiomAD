import RoundedGraphExtraction
import NativeRoundedLocal

/-! Round 149: native forward traversal over the independently specified real
    local jets. The reference stores one real pair per tape position and one
    ordered list of real derivative edges per instruction. -/
namespace AxiomADResearch.NativeRoundedForward
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal
open NativeRoundedNumericalBounds (point_numerical realValue)
open exact_ssa_extended (Instruction)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

abbrev Tape := alloc.vec.Vec Pair
abbrev EdgeTape := alloc.vec.Vec rounded_ssa.Edges
abbrev Inputs := Slice exact_matvec.ActiveWord
abbrev Code := Slice Instruction
abbrev RealTrace := Nat → RealPair
abbrev RealEdges := Nat → List RealEdge
abbrev RealState := RealTrace × RealEdges

/-- Dependent list reads avoid imposing an arbitrary default on machine words. -/
def listMatches {α β : Type} (p : α → β → Prop) (a : List α) (r : Nat → β) : Prop :=
  ∀ (i : Nat) (h : i < a.length), p a[i] (r i)

theorem matches_append {α β : Type} {p : α → β → Prop} {a : List α} {r : Nat → β}
    {x : α} {y : β} (hm : listMatches p a r) (hy : p x y) :
    listMatches p (a ++ [x]) (Function.update r a.length y) := by
  intro i hi
  by_cases h : i < a.length
  · rw [List.getElem_append_left h,Function.update_of_ne (by omega)]
    exact hm i h
  · have he : i = a.length := by simp at hi; omega
    subst i
    rw [List.getElem_append_right (Nat.le_refl _),Function.update_self]
    simpa using hy

theorem matches_set {α β : Type} {p : α → β → Prop} {a : List α} {r : Nat → β}
    {i : Nat} {x : α} {y : β} (hm : listMatches p a r) (hy : p x y) :
    listMatches p (a.set i x) (Function.update r i y) := by
  intro j hj
  have hb : j < a.length := by simpa using hj
  by_cases h : j = i
  · subst j
    rw [List.getElem_set_self,Function.update_self]
    exact hy
  · rw [List.getElem_set_ne (Ne.symm h),Function.update_of_ne h]
    exact hm j hb

noncomputable def inputReal (x : Inputs) (i : Nat) : RealPair :=
  if h : i < x.val.length then
    (realValue x.val[i].value.bv,realValue x.val[i].direction.bv)
  else (0,0)

/-- The fallback is never used at an executed position: the traversal proves
    that its instruction index is within the actual code slice. -/
def codeAt (c : Code) (i : Nat) : Instruction :=
  if h : i < c.val.length then c.val[i] else .Neg 0#usize

noncomputable def forwardRef (x : Inputs) (c : Code) : Nat → RealState
  | 0 => (inputReal x,fun _ => [])
  | k+1 =>
    let p := forwardRef x c k
    let n := codeAt c k
    (Function.update p.1 (x.length+k) (realPair n p.1),
     Function.update p.2 k (realEdges n p.1))

def visited (x : Inputs) (c : Code) (k : Nat) : Prop :=
  ∀ j < k, (∀ i ∈ indices (codeAt c j), i < x.length+j) ∧
    domain (codeAt c j) (forwardRef x c j).1

def forwardMatches (x : Inputs) (c : Code) (k : Nat) (t : Tape) (e : EdgeTape) : Prop :=
  t.length = x.length+k ∧ e.length = k ∧
  listMatches pairMatches t.val (forwardRef x c k).1 ∧
  listMatches edgesMatch e.val (forwardRef x c k).2 ∧ visited x c k

theorem point_matches (w : U64) : rounded_ssa.BoundedWord.point w ⦃ r => success r (fun b => wordMatches b (realValue w.bv)) ⦄ := by
  apply WP.spec_mono (point_numerical w)
  intro r hr b hb
  obtain ⟨hv,_,he⟩ := hr.2 b hb
  exact ⟨hv,(he _).mpr rfl⟩

theorem input_spec (x : Inputs) : rounded_ssa.input_trace x ⦃ r => success r (fun t =>
    t.length=x.length ∧ listMatches pairMatches t.val (inputReal x)) ⦄ := by
  unfold rounded_ssa.input_trace rounded_ssa.input_trace_loop
  apply loop.spec_decr_nat (fun p : Tape × Usize => x.length-p.2.val)
    (fun p => p.2.val ≤ x.length ∧ p.1.length=p.2.val ∧ listMatches pairMatches p.1.val (inputReal x)) _ _ _ ?_ ?_
  · rintro ⟨tr,i⟩ ⟨hi,hl,hm⟩
    dsimp only at hi hl hm ⊢
    unfold rounded_ssa.input_trace_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < x.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec x i hb)
      intro a ha
      apply WP.spec_bind (point_matches a.value)
      intro o ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
      | some v =>
        apply WP.spec_bind (point_matches a.direction)
        intro o' ho'
        cases o' with
        | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
        | some d =>
          apply WP.spec_bind (alloc.vec.Vec.push_spec tr (v,d) (by scalar_tac))
          intro tr' ht
          apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
          intro j hj
          have hj' : j.val=i.val+1 := by scalar_tac
          apply (WP.spec_ok _).mpr
          dsimp only
          refine ⟨⟨by omega,?_,?_⟩,by omega⟩
          · change tr'.val.length=j.val
            rw [ht,List.length_append,List.length_singleton,show tr.val.length=i.val from hl,hj']
          · have hp : pairMatches (v,d) (inputReal x i.val) := by
              rw [inputReal,dite_eq_left (show i.val < x.val.length from hb),← ha]
              exact ⟨ho v rfl,ho' d rfl⟩
            rw [ht]
            have hz := matches_append hm hp
            rw [show tr.val.length=i.val from hl] at hz
            have heq : Function.update (inputReal x) i.val (inputReal x i.val) = inputReal x := by
              funext k
              by_cases h : k=i.val
              · subst k; simp
              · exact Function.update_of_ne h _ _
            rwa [heq] at hz
    next h =>
      have he : i.val=x.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by intro t ht; cases ht; exact ⟨hl.trans he,hm⟩)
  · exact ⟨Nat.zero_le _,rfl,by intro i h; simp at h⟩

/-- Every saved edge list and every appended primal/tangent is linked to the
    same chronological real prefix. No arbitrary real trace premise. -/
theorem forward_step (x : Inputs) (c : Code) (k : Nat) (t : Tape) (e : EdgeTape)
    (hm : forwardMatches x c k t e) (z : rounded_ssa.Local)
    (hz : localMatches (alloc.vec.Vec.deref t) (codeAt c k) (forwardRef x c k).1 z)
    (t' : Tape) (e' : EdgeTape) (ht : t'.val=t.val++[z.pair]) (he : e'.val=e.val++[z.edges]) :
    forwardMatches x c (k+1) t' e' := by
  obtain ⟨hl,hel,htr,hed,hvis⟩ := hm
  have hs : traceMatches (alloc.vec.Vec.deref t) (forwardRef x c k).1 := by
    simpa [traceMatches,listMatches,alloc.vec.Vec.deref,Slice.from_val] using htr
  have hind := hz.1
  obtain ⟨hdom,hp,hg⟩ := hz.2 hs
  have htl : t.val.length=x.length+k := hl
  have hel' : e.val.length=k := hel
  refine ⟨?_,?_,?_,?_,?_⟩
  · change t'.val.length=x.length+(k+1)
    simp [ht,htl,Nat.add_assoc]
  · change e'.val.length=k+1
    simp [he,hel']
  · rw [ht]; simpa [forwardRef,htl] using matches_append htr hp
  · rw [he]; simpa [forwardRef,hel'] using matches_append hed hg
  · intro j hj
    by_cases h : j<k
    · exact hvis j h
    · have hje : j=k := by omega
      subst j
      exact ⟨fun i hi => by
        have h := hind i hi
        simpa [alloc.vec.Vec.deref,Slice.from_val,htl] using h,hdom⟩

theorem cap_value : exact_ssa.MAX_NODES.val = 1048576 := by simp [exact_ssa.MAX_NODES]

theorem cap_bound : 2*exact_ssa.MAX_NODES.val < Usize.max := by
  rw [cap_value]
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac

theorem forward_nodes_spec (x : Inputs) (c : Code) (tr : Tape)
    (hcap : x.length+c.length ≤ exact_ssa.MAX_NODES.val)
    (hinit : tr.length=x.length ∧ listMatches pairMatches tr.val (inputReal x)) :
    rounded_ssa.forward_nodes tr c ⦃ r => success r (fun v => forwardMatches x c c.length v.1 v.2) ⦄ := by
  unfold rounded_ssa.forward_nodes rounded_ssa.forward_nodes_loop
  apply loop.spec_decr_nat (fun p : Tape × EdgeTape × Usize => c.length-p.2.2.val)
    (fun p => p.2.2.val ≤ c.length ∧ forwardMatches x c p.2.2.val p.1 p.2.1) _ _ _ ?_ ?_
  · rintro ⟨t,e,i⟩ ⟨hi,hm⟩
    dsimp only at hi hm ⊢
    unfold rounded_ssa.forward_nodes_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < c.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec c i hb)
      intro n hn
      have hn' : n=codeAt c i.val := by rw [codeAt,dite_eq_left (show i.val<c.val.length from hb)]; exact hn
      apply WP.spec_bind (local_numerical (alloc.vec.Vec.deref t) n (forwardRef x c i.val).1)
      intro o ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
      | some z =>
        have ht : t.length=x.length+i.val := hm.1
        have he : e.length=i.val := hm.2.1
        have hmax := cap_bound
        apply WP.spec_bind (alloc.vec.Vec.push_spec t z.pair (by scalar_tac))
        intro t' ht'
        apply WP.spec_bind (alloc.vec.Vec.push_spec e z.edges (by scalar_tac))
        intro e' he'
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
        intro j hj
        have hj' : j.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [hj']
        exact forward_step x c i.val t e hm z (hn' ▸ ho z rfl) t' e' ht' he'
    next h =>
      have he : i.val=c.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by intro v hv; cases hv; simpa only [he] using hm)
  · refine ⟨Nat.zero_le _,?_,rfl,?_,?_,?_⟩
    · simpa using hinit.1
    · exact hinit.2
    · intro i hi; simp at hi
    · intro j hj; simp at hj

theorem forward_spec (x : Inputs) (c : Code) : rounded_ssa.forward x c ⦃ r => success r (fun v =>
    0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
    forwardMatches x c c.length v.1 v.2) ⦄ := by
  unfold rounded_ssa.forward
  dsimp only
  split
  · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
  next h =>
    have hx : x.length ≤ exact_ssa.MAX_NODES.val := by scalar_tac
    split
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    next h =>
      have hc : c.length ≤ exact_ssa.MAX_NODES.val := by scalar_tac
      have hmax := cap_bound
      apply WP.spec_bind (Usize.add_spec (x:=Slice.len x) (y:=Slice.len c) (by scalar_tac))
      intro total ht
      have ht' : total.val=x.length+c.length := ht
      split
      · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
      next h =>
        have hn : 0 < x.length+c.length := by scalar_tac
        split
        · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
        next h =>
          have hcap : x.length+c.length ≤ exact_ssa.MAX_NODES.val := by scalar_tac
          apply WP.spec_bind (input_spec x)
          intro o ho
          cases o with
          | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
          | some tr =>
            apply WP.spec_mono (forward_nodes_spec x c tr hcap (ho tr rfl))
            intro r hr v hv
            exact ⟨hn,hcap,hr v hv⟩

theorem public_forward (x : Inputs) (c : Code) : rounded_ssa.rounded_ssa_forward x c ⦃ r => success r (fun t =>
    0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
    t.length=x.length+c.length ∧ listMatches pairMatches t.val (forwardRef x c c.length).1 ∧ visited x c c.length) ⦄ := by
  unfold rounded_ssa.rounded_ssa_forward
  apply WP.spec_bind (forward_spec x c)
  intro o ho
  cases o with
  | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
  | some z =>
    have h := ho z rfl
    rcases z with ⟨t,e⟩
    exact (WP.spec_ok _).mpr (by intro v hv; cases hv; exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩)

/-- Appending an instruction never changes an earlier real pair or saved
    edge list. These identities expose the chronological reference to the
    classical calculus proof without requiring native arithmetic. -/
theorem reference_prefix_stable (x : Inputs) (c : Code) (k n : Nat) (h : k ≤ n) :
    (∀ i < x.length+k, (forwardRef x c n).1 i = (forwardRef x c k).1 i) ∧
    (∀ j < k, (forwardRef x c n).2 j = (forwardRef x c k).2 j) := by
  induction n with
  | zero =>
    have he : k=0 := by omega
    subst k
    exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    by_cases he : k=n+1
    · subst k; exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    have hk : k≤n := by omega
    obtain ⟨ht,hed⟩ := ih hk
    constructor
    · intro i hi
      rw [forwardRef]
      dsimp only
      rw [Function.update_of_ne (by omega)]
      exact ht i hi
    · intro j hj
      rw [forwardRef]
      dsimp only
      rw [Function.update_of_ne (by omega)]
      exact hed j hj

theorem reference_input (x : Inputs) (c : Code) (n i : Nat) (hi : i<x.length) :
    (forwardRef x c n).1 i = inputReal x i := by
  exact (reference_prefix_stable x c 0 n (Nat.zero_le _)).1 i (by simpa using hi)

theorem reference_instruction (x : Inputs) (c : Code) (n j : Nat) (hj : j<n) :
    (forwardRef x c n).1 (x.length+j) = realPair (codeAt c j) (forwardRef x c j).1 ∧
    (forwardRef x c n).2 j = realEdges (codeAt c j) (forwardRef x c j).1 := by
  obtain ⟨ht,he⟩ := reference_prefix_stable x c (j+1) n (by omega)
  constructor
  · rw [ht (x.length+j) (by omega),forwardRef]
    dsimp only
    rw [Function.update_self]
  · rw [he j (by omega),forwardRef]
    dsimp only
    rw [Function.update_self]

theorem edge_targets (n : Instruction) (xs : RealTrace) :
    (realEdges n xs).map Prod.fst = indices n := by
  cases n <;> rfl

theorem saved_edges_earlier (x : Inputs) (c : Code) (n j : Nat) (hv : visited x c n)
    (hj : j<n) (e : RealEdge) (he : e ∈ (forwardRef x c n).2 j) : e.1 < x.length+j := by
  rw [(reference_instruction x c n j hj).2] at he
  apply (hv j hj).1
  rw [← edge_targets (codeAt c j) (forwardRef x c j).1]
  exact List.mem_map.mpr ⟨e,he,rfl⟩

end AxiomADResearch.NativeRoundedForward
