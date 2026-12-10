import NativeExactSsaExtendedTraversal

namespace AxiomADResearch.NativeExactSsaExtendedReverse
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof (Pair)
open NativeExactSsaForwardProof (Tape)
open NativeExactSsaReverseProof (zero one vec_read vec_write initial initial_length)
open NativeExactSsaExtendedEdges NativeExactSsaExtendedTraversal
open exact_ssa_extended (Edge Edges)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem optional_length (adj out : List Pair) (edge : Option Edge) (seed : Pair)
    (hp : optionalEdge adj edge seed (some out)) : out.length=adj.length := by
  cases edge with
  | none => have he : out=adj := Option.some.inj hp; simp [he]
  | some e => exact accumulation_length adj out e seed hp

theorem node_length (adj out : List Pair) (edges : Edges) (seed : Pair)
    (hp : nodePolicy adj edges seed (some out)) : out.length=adj.length := by
  obtain ⟨o,ho,h⟩ := hp
  cases o with
  | none => contradiction
  | some a =>
    obtain ⟨p,hp,h⟩ := h
    cases p with
    | none => contradiction
    | some b =>
      exact (optional_length b out edges.third seed h).trans ((optional_length a b edges.second seed hp).trans (accumulation_length adj a edges.first seed ho))

theorem init_loop_spec (n : Usize) :
    exact_ssa_extended.initial_adj_loop n (alloc.vec.Vec.new Pair) 0#usize ⦃ r => r.val=List.replicate n.val zero ⦄ := by
  unfold exact_ssa_extended.initial_adj_loop
  apply loop.spec_decr_nat (fun p : Tape×Usize => n.val-p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.val=List.replicate p.2.val zero) _ _ _ ?_ ?_
  · rintro ⟨adj,k⟩ ⟨hk,ha⟩
    dsimp only at hk ha ⊢
    have hl : adj.length=k.val := by change adj.val.length=k.val; simp [ha]
    unfold exact_ssa_extended.initial_adj_loop.body
    split
    next h =>
      have hb : k.val < n.val := h
      apply WP.spec_bind (alloc.vec.Vec.push_spec adj zero (by scalar_tac))
      intro adj' ha'
      apply WP.spec_bind (Usize.add_spec (x:=k) (y:=1#usize) (by scalar_tac))
      intro j hj
      have he : j.val=k.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨by omega,?_⟩,by omega⟩
      rw [ha',ha,he,List.replicate_succ']
    next h =>
      have he : k.val=n.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [he] using ha)
  · simp

theorem initial_spec (n : Usize) : exact_ssa_extended.initial_adj n ⦃ r => r.val=initial n.val ⦄ := by
  unfold exact_ssa_extended.initial_adj
  apply WP.spec_bind (init_loop_spec n)
  intro adj ha
  have hl : adj.length=n.val := by change adj.val.length=n.val; simp [ha]
  split
  next h =>
    have hb : 0 < n.val := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x:=n) (y:=1#usize) (by scalar_tac))
    intro i hi
    have hi' : i.val=n.val-1 := hi.1
    apply WP.spec_bind (vec_write adj i (by omega))
    intro back hback
    apply (WP.spec_ok _).mpr
    rw [hback]
    change (adj.set i one).val=initial n.val
    rw [alloc.vec.Vec.set_val_eq,ha,hi']; rfl
  next h =>
    have hz : n.val=0 := by scalar_tac
    exact (WP.spec_ok _).mpr (by simp [ha,hz,initial])

/-- Independent descending fold of the saved, ordered pullback edges.
    Unlike the forward fold, repeated target indices update the same list. -/
def reverseStep (inputs : Nat) (edges : List Edges) (s : Nat) (adj : List Pair) : Option (List Pair) → Prop :=
  let k := edges.length-(s+1)
  nodePolicy adj edges[k]! adj[inputs+k]!

abbrev reversePrefix (inputs : Nat) (edges : List Edges) (adj : List Pair) :=
  prefixFold adj (reverseStep inputs edges)

theorem reverse_functional (inputs : Nat) (edges : List Edges) (adj : List Pair) (n : Nat) :
    Functional (reversePrefix inputs edges adj n) :=
  prefix_functional _ _ (fun _ _ => node_functional _ _ _) n

theorem reverse_length (inputs : Nat) (edges : List Edges) (adj : List Pair) (n : Nat) (out : List Pair)
    (hp : reversePrefix inputs edges adj n (some out)) : out.length=adj.length :=
  prefix_invariant adj (reverseStep inputs edges) (fun _ a => a.length=adj.length) rfl
    (fun _ _ _ ha hb => (node_length _ _ _ _ hb).trans ha) n out hp

def reversePolicy (inputs : Nat) (edges : List Edges) (adj : List Pair) (r : Option (List Pair)) : Prop :=
  if inputs+edges.length=adj.length then reversePrefix inputs edges adj edges.length r else r=none

theorem reverse_policy_functional (inputs : Nat) (edges : List Edges) (adj : List Pair) :
    Functional (reversePolicy inputs edges adj) := by
  unfold reversePolicy
  split
  · exact reverse_functional _ _ _ _
  · intro r s hr hs; exact hr.trans hs.symm

theorem reverse_loop_spec (inputs : Usize) (edges : Slice Edges) (adj : Tape)
    (hv : inputs.val+edges.length=adj.length) :
    exact_ssa_extended.reverse_loop inputs edges adj (Slice.len edges) ⦃ r => reversePrefix inputs.val edges.val adj.val edges.length (r.map (fun v => v.val)) ⦄ := by
  unfold exact_ssa_extended.reverse_loop
  apply loop.spec_decr_nat (fun p : Tape×Usize => p.2.val)
    (fun p => p.2.val≤edges.length ∧ p.1.length=adj.length ∧
      reversePrefix inputs.val edges.val adj.val (edges.length-p.2.val) (some p.1.val)) _ _ _ ?_ ?_
  · rintro ⟨a,k⟩ ⟨hk,hl,hp⟩
    dsimp only at hk hl hp ⊢
    unfold exact_ssa_extended.reverse_loop.body
    split
    next h =>
      have hb : 0 < k.val := by scalar_tac
      apply WP.spec_bind (Usize.sub_spec (x:=k) (y:=1#usize) (by scalar_tac))
      intro j hj
      have hj' : j.val=k.val-1 := hj.1
      have hje : j.val<edges.length := by omega
      have hsum : inputs.val+j.val<a.length := by omega
      apply WP.spec_bind (Usize.add_spec (x:=inputs) (y:=j) (by scalar_tac))
      intro i hi
      have hi' : i.val=inputs.val+j.val := hi
      apply WP.spec_bind (vec_read a i (by omega))
      intro seed hseed
      apply WP.spec_bind (Slice.index_usize_spec edges j hje)
      intro e he
      have he' : e=edges.val[j.val]! := by simpa only [getElem!_pos edges.val j.val hje] using he
      apply WP.spec_bind (reverse_node_spec a e seed)
      intro o ho
      rw [he',hseed,hi'] at ho
      have hstep : reversePrefix inputs.val edges.val adj.val (edges.length-k.val+1) (o.map (fun v=>v.val)) := by
        change RBind (reversePrefix inputs.val edges.val adj.val (edges.length-k.val)) _ _
        refine ⟨some a.val,hp,?_⟩
        change nodePolicy a.val edges.val[edges.val.length-(edges.length-k.val+1)]! a.val[inputs.val+(edges.val.length-(edges.length-k.val+1))]! _
        have heq : edges.val.length-(edges.length-k.val+1)=j.val := by change edges.length-(edges.length-k.val+1)=j.val; omega
        rw [heq]; exact ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (prefix_failure _ _ _ _ (by omega) hstep)
      | some v =>
        have hlen : v.length=adj.length := (node_length _ _ _ _ ho).trans hl
        have hs : edges.length-j.val=edges.length-k.val+1 := by omega
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,hlen,?_⟩,by omega⟩
        rw [hs]; exact hstep
    next h =>
      have hz : k.val=0 := by scalar_tac
      exact (WP.spec_ok _).mpr (by change reversePrefix inputs.val edges.val adj.val edges.length (some a.val); simpa only [hz,Nat.sub_zero] using hp)
  · simp [reversePrefix,prefixFold,Return]

theorem reverse_spec (inputs : Usize) (edges : Slice Edges) (adj : Tape) :
    exact_ssa_extended.reverse inputs edges adj ⦃ r => reversePolicy inputs.val edges.val adj.val (r.map (fun v => v.val)) ⦄ := by
  unfold exact_ssa_extended.reverse
  dsimp only
  split
  next h =>
    have hb : adj.length < inputs.val := h
    have hn : inputs.val+edges.length≠adj.length := by omega
    simp [WP.spec_ok,reversePolicy,show inputs.val+edges.val.length≠adj.val.length from hn]
  next h =>
    have hb : inputs.val≤adj.length := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x:=alloc.vec.Vec.len adj) (y:=inputs) hb)
    intro i hi
    have hi' : i.val=adj.length-inputs.val := hi.1
    split
    next h =>
      have hn : edges.length≠i.val := by intro he; have he' : Slice.len edges=i := UScalar.eq_of_val_eq he; simp [he'] at h
      have hn' : inputs.val+edges.length≠adj.length := by omega
      simp [WP.spec_ok,reversePolicy,show inputs.val+edges.val.length≠adj.val.length from hn']
    next h =>
      have he : edges.length=i.val := by scalar_tac
      have hv : inputs.val+edges.length=adj.length := by omega
      simp only [reversePolicy,show inputs.val+edges.val.length=adj.val.length from hv,ite_true]
      exact reverse_loop_spec inputs edges adj hv

end AxiomADResearch.NativeExactSsaExtendedReverse
