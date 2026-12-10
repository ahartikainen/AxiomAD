import NativeExactSsaExtendedLocal

namespace AxiomADResearch.NativeExactSsaExtendedTraversal
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof (Pair)
open NativeExactMatvecProof (Words)
open NativeExactSsaForwardProof (Tape cap cap_value binaryPolicy binary_functional)
open NativeExactSsaReverseProof (zero one vec_read vec_write initial initial_length)
open NativeExactSsaExtendedLocal
open exact_ssa_extended (Instruction Edge Edges NodeJet)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev Code := Slice Instruction
abbrev EdgeTape := alloc.vec.Vec Edges
abbrev Forward := List Pair × List Edges

/-- A deterministic relational fold over chronological positions. Failure
    propagates without changing the evaluation order. -/
def prefixFold {α : Type} (base : α) (step : Nat → α → Option α → Prop) (n : Nat) : Option α → Prop :=
  Nat.rec (Return base) (fun k prior => RBind prior (step k)) n

theorem prefix_functional {α : Type} (base : α) (step : Nat → α → Option α → Prop)
    (hf : ∀ i a, Functional (step i a)) (n : Nat) : Functional (prefixFold base step n) := by
  induction n with
  | zero => exact return_functional _
  | succ n ih => exact rbind_functional ih (hf n)

theorem prefix_failure {α : Type} (base : α) (step : Nat → α → Option α → Prop)
    (i j : Nat) (h : i ≤ j) (hp : prefixFold base step i none) : prefixFold base step j none := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using hp
  | succ d ih =>
    change RBind (prefixFold base step (i+d)) _ none
    exact ⟨none,ih (by omega),rfl⟩

theorem prefix_invariant {α : Type} (base : α) (step : Nat → α → Option α → Prop)
    (P : Nat → α → Prop) (h0 : P 0 base)
    (hs : ∀ i a b, P i a → step i a (some b) → P (i+1) b)
    (n : Nat) (a : α) (hp : prefixFold base step n (some a)) : P n a := by
  induction n generalizing a with
  | zero => have he : a=base := Option.some.inj hp; simpa [he] using h0
  | succ n ih =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some old => exact hs n old a (ih old ho) h

/-- Input admission uses the same canonicalizing addition as the runtime. -/
def inputStep (x : Words) (i : Nat) (tr : List Pair) : Option (List Pair) → Prop :=
  RBind (binaryPolicy 0#u8 (x.val[i]!.value,x.val[i]!.direction) zero) (fun p => Return (tr++[p]))

abbrev inputPrefix (x : Words) := prefixFold [] (inputStep x)

theorem input_functional (x : Words) (n : Nat) : Functional (inputPrefix x n) :=
  prefix_functional _ _ (fun _ _ => rbind_functional (binary_functional _ _ _) (fun _ => return_functional _)) n

theorem input_length (x : Words) (n : Nat) (tr : List Pair) (hp : inputPrefix x n (some tr)) : tr.length=n := by
  apply prefix_invariant [] (inputStep x) (fun i a => a.length=i) rfl _ n tr hp
  intro i a b ha hb
  obtain ⟨o,ho,h⟩ := hb
  cases o with
  | none => contradiction
  | some p => have he : b=a++[p] := Option.some.inj h; simp [he,ha]

theorem input_spec (x : Words) : exact_ssa_extended.input_trace x ⦃ r => inputPrefix x x.length (r.map (fun v => v.val)) ⦄ := by
  unfold exact_ssa_extended.input_trace exact_ssa_extended.input_trace_loop
  apply loop.spec_decr_nat (fun p : Tape × Usize => x.length-p.2.val)
    (fun p => p.2.val ≤ x.length ∧ p.1.length=p.2.val ∧ inputPrefix x p.2.val (some p.1.val)) _ _ _ ?_ ?_
  · rintro ⟨tr,i⟩ ⟨hi,hl,hp⟩
    dsimp only at hi hl hp ⊢
    unfold exact_ssa_extended.input_trace_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < x.length := h
      apply WP.spec_bind (Slice.index_usize_spec x i hb)
      intro a ha
      have he : a=x.val[i.val]! := by simpa only [getElem!_pos x.val i.val hb] using ha
      apply WP.spec_bind (NativeExactSsaExtendedEdges.sum_spec (a.value,a.direction) zero)
      intro o ho
      rw [he] at ho
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        exact prefix_failure _ _ (i.val+1) x.length (by omega) ⟨some tr.val,hp,none,ho,rfl⟩
      | some v =>
        apply WP.spec_bind (alloc.vec.Vec.push_spec tr v (by scalar_tac))
        intro tr' ht
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
        intro j hj
        have hj' : j.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · change tr'.val.length=j.val
          rw [ht,List.length_append,List.length_singleton,show tr.val.length=i.val from hl,hj']
        · rw [hj']
          exact ⟨some tr.val,hp,some v,ho,congrArg some ht⟩
    next h =>
      have he : i.val=x.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by change inputPrefix x x.length (some tr.val); simpa only [he] using hp)
  · exact ⟨Nat.zero_le _,rfl,rfl⟩

/-- Chronological forward pass: append both the value/tangent and the
    local ordered pullback coefficients. The local policy checks indices. -/
def forwardStep (c : Code) (i : Nat) (state : Forward) : Option Forward → Prop :=
  RBind (localPolicy state.1 c.val[i]!) (fun n => Return (state.1++[n.pair],state.2++[n.edges]))

abbrev forwardPrefix (tr : List Pair) (c : Code) := prefixFold (tr,[]) (forwardStep c)

theorem forward_functional (tr : List Pair) (c : Code) (n : Nat) : Functional (forwardPrefix tr c n) :=
  prefix_functional _ _ (fun _ (a : Forward) => rbind_functional (local_functional a.1 _) (fun _ => return_functional _)) n

theorem forward_lengths (tr : List Pair) (c : Code) (n : Nat) (state : Forward)
    (hp : forwardPrefix tr c n (some state)) : state.1.length=tr.length+n ∧ state.2.length=n := by
  apply prefix_invariant (tr,[]) (forwardStep c) (fun i a => a.1.length=tr.length+i ∧ a.2.length=i) (by simp) _ n state hp
  intro i a b ha hb
  obtain ⟨o,ho,h⟩ := hb
  cases o with
  | none => contradiction
  | some z =>
    have he : b=(a.1++[z.pair],a.2++[z.edges]) := Option.some.inj h
    simp [he,ha.1,ha.2,Nat.add_assoc]

theorem forward_spec (tr : Tape) (c : Code) (hcap : tr.length+c.length ≤ cap) :
    exact_ssa_extended.forward_nodes tr c ⦃ r => forwardPrefix tr.val c c.length (r.map (fun v => (v.1.val,v.2.val))) ⦄ := by
  unfold exact_ssa_extended.forward_nodes exact_ssa_extended.forward_nodes_loop
  apply loop.spec_decr_nat (fun p : Tape × EdgeTape × Usize => c.length-p.2.2.val)
    (fun p => p.2.2.val ≤ c.length ∧ p.1.length=tr.length+p.2.2.val ∧ p.2.1.length=p.2.2.val ∧
      forwardPrefix tr.val c p.2.2.val (some (p.1.val,p.2.1.val))) _ _ _ ?_ ?_
  · rintro ⟨t,e,i⟩ ⟨hi,ht,he,hp⟩
    dsimp only at hi ht he hp ⊢
    unfold exact_ssa_extended.forward_nodes_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < c.length := h
      apply WP.spec_bind (Slice.index_usize_spec c i hb)
      intro n hn
      have hn' : n=c.val[i.val]! := by simpa only [getElem!_pos c.val i.val hb] using hn
      apply WP.spec_bind (local_spec (alloc.vec.Vec.deref t) n)
      intro o ho
      have hd : (alloc.vec.Vec.deref t).val=t.val := by simp [alloc.vec.Vec.deref,Slice.from_val]
      rw [hd,hn'] at ho
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        exact prefix_failure _ _ (i.val+1) c.length (by omega) ⟨some (t.val,e.val),hp,none,ho,rfl⟩
      | some z =>
        have hmax : cap < Usize.max := by
          change 1048576 < Usize.max
          rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
        apply WP.spec_bind (alloc.vec.Vec.push_spec t z.pair (by scalar_tac))
        intro t' ht'
        apply WP.spec_bind (alloc.vec.Vec.push_spec e z.edges (by scalar_tac))
        intro e' he'
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
        intro j hj
        have hj' : j.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_,?_⟩,by omega⟩
        · change t'.val.length=tr.length+j.val
          rw [ht',List.length_append,List.length_singleton,show t.val.length=tr.length+i.val from ht,hj',Nat.add_assoc]
        · change e'.val.length=j.val
          rw [he',List.length_append,List.length_singleton,show e.val.length=i.val from he,hj']
        · rw [hj']
          exact ⟨some (t.val,e.val),hp,some z,ho,congrArg some (Prod.ext ht' he')⟩
    next h =>
      have hi' : i.val=c.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by change forwardPrefix tr.val c c.length (some (t.val,e.val)); simpa only [hi'] using hp)
  · simp [forwardPrefix,prefixFold,Return]

end AxiomADResearch.NativeExactSsaExtendedTraversal
