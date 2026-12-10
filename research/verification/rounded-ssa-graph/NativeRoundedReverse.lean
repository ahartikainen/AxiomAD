import NativeRoundedForward

/-! Native reverse traversal: a single final-output seed and one update for
    each saved operand occurrence, in the original order. The real reference
    uses exact real arithmetic and no native arithmetic or branch outcomes. -/
namespace AxiomADResearch.NativeRoundedReverse
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable def initialRef (n : Nat) : RealTrace :=
  if 0 < n then Function.update (fun _ => (0,0)) (n-1) (1,0) else fun _ => (0,0)

noncomputable def addRef (a b : RealPair) : RealPair := (a.1+b.1,a.2+b.2)
noncomputable def mulRef (a b : RealPair) : RealPair := (a.1*b.1,a.2*b.1+a.1*b.2)
noncomputable def accumulateRef (r : RealTrace) (e : RealEdge) (seed : RealPair) : RealTrace :=
  Function.update r e.1 (addRef (r e.1) (mulRef seed e.2))
noncomputable def nodeRef (r : RealTrace) (es : List RealEdge) (seed : RealPair) : RealTrace :=
  es.foldl (fun a e => accumulateRef a e seed) r
noncomputable def reversePrefix (inputs count : Nat) (es : RealEdges) (start : RealTrace) : Nat → RealTrace
  | 0 => start
  | s+1 =>
    let k := count-(s+1)
    let a := reversePrefix inputs count es start s
    nodeRef a (es k) (a (inputs+k))

/-- The native vector primitives only expose a dependent in-range lookup and
    a single-position replacement; no unrelated entries are changed. -/
theorem vec_read (v : Tape) (i : Usize) (h : i.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Pair) v i ⦃ p => p=v.val[i.val] ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact alloc.vec.Vec.index_usize_spec v i h

theorem vec_write (v : Tape) (i : Usize) (h : i.val < v.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Pair) v i ⦃ p => p.2 = v.set i ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  apply WP.spec_mono (alloc.vec.Vec.index_mut_usize_spec v i h)
  intro p hp; exact hp.2

theorem initial_loop_spec (n : Usize) (z : Bounded) (hz : wordMatches z 0) :
    rounded_ssa.initial_adj_loop n z (alloc.vec.Vec.new Pair) 0#usize ⦃ a =>
      a.length=n.val ∧ listMatches pairMatches a.val (fun _ => (0,0)) ⦄ := by
  unfold rounded_ssa.initial_adj_loop
  apply loop.spec_decr_nat (fun p : Tape×Usize => n.val-p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.length=p.2.val ∧ listMatches pairMatches p.1.val (fun _ => (0,0))) _ _ _ ?_ ?_
  · rintro ⟨adj,k⟩ ⟨hk,hl,hm⟩
    dsimp only at hk hl hm ⊢
    unfold rounded_ssa.initial_adj_loop.body
    split
    next h =>
      have hb : k.val < n.val := by scalar_tac
      apply WP.spec_bind (alloc.vec.Vec.push_spec adj (z,z) (by scalar_tac))
      intro adj' ha'
      apply WP.spec_bind (Usize.add_spec (x:=k) (y:=1#usize) (by scalar_tac))
      intro j hj
      have he : j.val=k.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨by omega,?_,?_⟩,by omega⟩
      · change adj'.val.length=j.val
        rw [ha',List.length_append,List.length_singleton,show adj.val.length=k.val from hl,he]
      · rw [ha']
        have hnew := matches_append hm (show pairMatches (z,z) (0,0) from ⟨hz,hz⟩)
        have heq : Function.update (fun _ : Nat => ((0,0) : RealPair)) adj.val.length (0,0) = fun _ => (0,0) := by
          funext i; by_cases h : i=adj.val.length
          · subst i; simp
          · exact Function.update_of_ne h _ _
        rwa [heq] at hnew
    next h =>
      have he : k.val=n.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hl.trans he,hm⟩
  · exact ⟨Nat.zero_le _,rfl,by intro i h; simp at h⟩

theorem initial_spec (n : Usize) : rounded_ssa.initial_adj n ⦃ a =>
    a.length=n.val ∧ listMatches pairMatches a.val (initialRef n.val) ⦄ := by
  unfold rounded_ssa.initial_adj
  apply WP.spec_bind constant_zero
  intro z hz
  apply WP.spec_bind (initial_loop_spec n z hz)
  intro a ha
  split
  next h =>
    have hb : 0 < n.val := by scalar_tac
    apply WP.spec_bind constant_one
    intro one hone
    apply WP.spec_bind (Usize.sub_spec (x:=n) (y:=1#usize) (by scalar_tac))
    intro i hi
    have hi' : i.val=n.val-1 := hi.1
    apply WP.spec_bind (vec_write a i (by have hl := ha.1; omega))
    intro back hback
    apply (WP.spec_ok _).mpr
    rw [hback]
    change (a.set i (one,z)).val.length=n.val ∧ listMatches pairMatches (a.set i (one,z)).val (initialRef n.val)
    rw [alloc.vec.Vec.set_val_eq, List.length_set,show a.val.length=n.val from ha.1]
    refine ⟨rfl,?_⟩
    simpa [initialRef,hb,hi'] using matches_set (i:=i.val) ha.2 (show pairMatches (one,z) (1,0) from ⟨hone,hz⟩)
  next h =>
    have hn : ¬ 0 < n.val := by scalar_tac
    exact (WP.spec_ok _).mpr (by simpa [initialRef,hn] using ha)

theorem accumulate_spec (adj : Tape) (edge : rounded_ssa.Edge) (seed : Pair)
    (a : RealTrace) (e : RealEdge) (s : RealPair)
    (ha : listMatches pairMatches adj.val a) (he : edgeMatches edge e) (hs : pairMatches seed s) :
    rounded_ssa.accumulate adj edge seed ⦃ o => success o (fun out =>
      out.length=adj.length ∧ listMatches pairMatches out.val (accumulateRef a e s)) ⦄ := by
  unfold rounded_ssa.accumulate
  dsimp only
  split
  · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
  next h =>
    have hb : edge.target.val < adj.length := by scalar_tac
    apply WP.spec_bind (pair_mul_matches (C:=True) (fun _ => hs) (fun _ => he.2))
    intro o ho
    cases o with
    | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    | some contribution =>
      have hm := ho contribution rfl True.intro
      apply WP.spec_bind (vec_read adj edge.target hb)
      intro p hp
      have hp' : pairMatches p (a e.1) := by
        rw [hp,← he.1]
        exact ha edge.target.val hb
      apply WP.spec_bind (pair_add_matches (C:=True) (fun _ => hp') (fun _ => hm))
      intro o' ho'
      cases o' with
      | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
      | some v =>
        have hv := ho' v rfl True.intro
        apply WP.spec_bind (vec_write adj edge.target hb)
        intro back hback
        apply (WP.spec_ok _).mpr
        intro out hout
        cases hout
        rw [hback]
        change (adj.set edge.target v).val.length=adj.val.length ∧
          listMatches pairMatches (adj.set edge.target v).val (accumulateRef a e s)
        rw [alloc.vec.Vec.set_val_eq,List.length_set]
        refine ⟨rfl,?_⟩
        have hf : pairMatches v (addRef (a e.1) (mulRef s e.2)) := hv
        simpa [accumulateRef,he.1] using matches_set (i:=edge.target.val) ha hf

/-- Independent fold over the edge list. Repeated indices are not coalesced,
    and each update uses the same captured seed for this node. -/
theorem reverse_node_spec (adj : Tape) (es : rounded_ssa.Edges) (seed : Pair)
    (a : RealTrace) (rs : List RealEdge) (s : RealPair)
    (ha : listMatches pairMatches adj.val a) (he : edgesMatch es rs) (hs : pairMatches seed s) :
    rounded_ssa.reverse_node adj es seed ⦃ o => success o (fun out =>
      out.length=adj.length ∧ listMatches pairMatches out.val (nodeRef a rs s)) ⦄ := by
  rcases es with ⟨first,second,third⟩
  cases second with
  | none =>
    cases third with
    | none =>
      rcases rs with _ | ⟨r,rs⟩
      · simp [edgesMatch] at he
      rcases rs with _ | ⟨_,_⟩
      · simp only [edgesMatch] at he
        unfold rounded_ssa.reverse_node
        dsimp only
        apply WP.spec_bind (accumulate_spec adj first seed a r s ha he hs)
        intro o ho
        cases o with
        | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
        | some v =>
          exact (WP.spec_ok _).mpr (by intro out hout; cases hout; simpa [nodeRef] using ho v rfl)
      · simp [edgesMatch] at he
    | some _ =>
      simp [edgesMatch] at he
  | some second =>
    cases third with
    | none =>
      rcases rs with _ | ⟨r,rs⟩
      · simp [edgesMatch] at he
      rcases rs with _ | ⟨r',rs⟩
      · simp [edgesMatch] at he
      rcases rs with _ | ⟨_,_⟩
      · simp only [edgesMatch] at he
        unfold rounded_ssa.reverse_node
        dsimp only
        apply WP.spec_bind (accumulate_spec adj first seed a r s ha he.1 hs)
        intro o ho
        cases o with
        | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
        | some v =>
          have hv := ho v rfl
          apply WP.spec_bind (accumulate_spec v second seed (accumulateRef a r s) r' s hv.2 he.2 hs)
          intro o' ho'
          cases o' with
          | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
          | some w =>
            have hw := ho' w rfl
            exact (WP.spec_ok _).mpr (by intro out hout; cases hout; exact ⟨hw.1.trans hv.1,hw.2⟩)
      · simp [edgesMatch] at he
    | some third =>
      rcases rs with _ | ⟨r,rs⟩
      · simp [edgesMatch] at he
      rcases rs with _ | ⟨r',rs⟩
      · simp [edgesMatch] at he
      rcases rs with _ | ⟨r'',rs⟩
      · simp [edgesMatch] at he
      rcases rs with _ | ⟨_,_⟩
      · simp only [edgesMatch] at he
        unfold rounded_ssa.reverse_node
        dsimp only
        apply WP.spec_bind (accumulate_spec adj first seed a r s ha he.1 hs)
        intro o ho
        cases o with
        | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
        | some v =>
          have hv := ho v rfl
          apply WP.spec_bind (accumulate_spec v second seed (accumulateRef a r s) r' s hv.2 he.2.1 hs)
          intro o' ho'
          cases o' with
          | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
          | some w =>
            have hw := ho' w rfl
            apply WP.spec_bind (accumulate_spec w third seed (accumulateRef (accumulateRef a r s) r' s) r'' s hw.2 he.2.2 hs)
            intro o'' ho''
            cases o'' with
            | none => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
            | some u =>
              have hu := ho'' u rfl
              exact (WP.spec_ok _).mpr (by intro out hout; cases hout; exact ⟨hu.1.trans (hw.1.trans hv.1),hu.2⟩)
      · simp [edgesMatch] at he

theorem reverse_loop_spec (inputs : Usize) (edges : Slice rounded_ssa.Edges) (adj : Tape)
    (es : RealEdges) (a : RealTrace) (hv : inputs.val+edges.length=adj.length)
    (he : listMatches edgesMatch edges.val es) (ha : listMatches pairMatches adj.val a) :
    rounded_ssa.reverse_loop inputs edges adj (Slice.len edges) ⦃ o => success o (fun out =>
      out.length=adj.length ∧ listMatches pairMatches out.val (reversePrefix inputs.val edges.length es a edges.length)) ⦄ := by
  unfold rounded_ssa.reverse_loop
  apply loop.spec_decr_nat (fun p : Tape×Usize => p.2.val)
    (fun p => p.2.val≤edges.length ∧ p.1.length=adj.length ∧ listMatches pairMatches p.1.val
      (reversePrefix inputs.val edges.length es a (edges.length-p.2.val))) _ _ _ ?_ ?_
  · rintro ⟨v,k⟩ ⟨hk,hl,hm⟩
    dsimp only at hk hl hm ⊢
    unfold rounded_ssa.reverse_loop.body
    split
    next h =>
      have hb : 0 < k.val := by scalar_tac
      apply WP.spec_bind (Usize.sub_spec (x:=k) (y:=1#usize) (by scalar_tac))
      intro j hj
      have hj' : j.val=k.val-1 := hj.1
      have hje : j.val<edges.length := by omega
      have hsum : inputs.val+j.val<v.length := by omega
      apply WP.spec_bind (Usize.add_spec (x:=inputs) (y:=j) (by scalar_tac))
      intro i hi
      have hi' : i.val=inputs.val+j.val := hi
      apply WP.spec_bind (vec_read v i (by omega))
      intro seed hseed
      apply WP.spec_bind (Slice.index_usize_spec edges j hje)
      intro e hed
      let r := reversePrefix inputs.val edges.length es a (edges.length-k.val)
      have hs : pairMatches seed (r (inputs.val+j.val)) := by
        rw [hseed,← hi']; exact hm i.val (by change i.val<v.length; omega)
      have he' : edgesMatch e (es j.val) := by rw [hed]; exact he j.val hje
      apply WP.spec_bind (reverse_node_spec v e seed r (es j.val) (r (inputs.val+j.val)) hm he' hs)
      intro o ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by intro out hout; contradiction)
      | some out =>
        have hout := ho out rfl
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,hout.1.trans hl,?_⟩,by omega⟩
        have hn : edges.length-j.val=edges.length-k.val+1 := by omega
        rw [hn,reversePrefix]
        have heq : edges.length-(edges.length-k.val+1)=j.val := by omega
        rw [heq]
        exact hout.2
    next h =>
      have hz : k.val=0 := by scalar_tac
      exact (WP.spec_ok _).mpr (by intro out hout; cases hout; exact ⟨hl,by simpa [hz] using hm⟩)
  · refine ⟨by simp,rfl,?_⟩
    simpa [reversePrefix] using ha

theorem reverse_spec (inputs : Usize) (edges : Slice rounded_ssa.Edges) (adj : Tape)
    (es : RealEdges) (a : RealTrace) (hv : inputs.val+edges.length=adj.length)
    (he : listMatches edgesMatch edges.val es) (ha : listMatches pairMatches adj.val a) :
    rounded_ssa.reverse inputs edges adj ⦃ o => success o (fun out =>
      out.length=adj.length ∧ listMatches pairMatches out.val (reversePrefix inputs.val edges.length es a edges.length)) ⦄ := by
  unfold rounded_ssa.reverse
  dsimp only
  split
  · exact (WP.spec_ok _).mpr (by intro out hout; contradiction)
  next h =>
    have hb : inputs.val≤adj.length := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x:=alloc.vec.Vec.len adj) (y:=inputs) hb)
    intro i hi
    split
    · exact (WP.spec_ok _).mpr (by intro out hout; contradiction)
    · exact reverse_loop_spec inputs edges adj es a hv he ha

/-- Successful public rounded AD returns the entire real forward and reverse
    recurrence, enclosed componentwise. The reference derives from the input
    words and the program; it is not supplied as a caller premise. -/
theorem public_ad (x : Inputs) (c : Code) : rounded_ssa.rounded_ssa_ad x c ⦃ o => success o (fun v =>
    0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
    v.1.length=x.length+c.length ∧ v.2.length=x.length+c.length ∧
    visited x c c.length ∧ listMatches pairMatches v.1.val (forwardRef x c c.length).1 ∧
    listMatches pairMatches v.2.val (reversePrefix x.length c.length (forwardRef x c c.length).2
      (initialRef (x.length+c.length)) c.length)) ⦄ := by
  unfold rounded_ssa.rounded_ssa_ad
  apply WP.spec_bind (forward_spec x c)
  intro o ho
  cases o with
  | none => exact (WP.spec_ok _).mpr (by intro out hout; contradiction)
  | some z =>
    have hz := ho z rfl
    rcases z with ⟨trace,edges⟩
    obtain ⟨hn,hcap,ht,he,htr,hed,hvis⟩ := hz
    dsimp only
    apply WP.spec_bind (initial_spec (alloc.vec.Vec.len trace))
    intro adj ha
    have hal : adj.length=x.length+c.length := ha.1.trans ht
    have hs : (alloc.vec.Vec.deref edges).length=c.length := by
      simpa [alloc.vec.Vec.deref,Slice.from_val] using he
    have hm : listMatches edgesMatch (alloc.vec.Vec.deref edges).val (forwardRef x c c.length).2 := by
      simpa [alloc.vec.Vec.deref,Slice.from_val] using hed
    have ha' : listMatches pairMatches adj.val (initialRef (x.length+c.length)) := by
      have h := ha.2
      change listMatches pairMatches adj.val (initialRef trace.length) at h
      rwa [ht] at h
    apply WP.spec_bind (reverse_spec (Slice.len x) (alloc.vec.Vec.deref edges) adj
      (forwardRef x c c.length).2 (initialRef (x.length+c.length)) (by change x.length+_ = _; omega) hm ha')
    intro o' ho'
    cases o' with
    | none => exact (WP.spec_ok _).mpr (by intro out hout; contradiction)
    | some out =>
      have hout := ho' out rfl
      apply (WP.spec_ok _).mpr
      intro v hv; cases hv
      refine ⟨hn,hcap,ht,hout.1.trans hal,hvis,htr,?_⟩
      simpa [hs] using hout.2

end AxiomADResearch.NativeRoundedReverse
