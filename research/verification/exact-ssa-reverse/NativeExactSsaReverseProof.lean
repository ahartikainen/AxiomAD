import NativeExactSsaForwardProof

namespace AxiomADResearch.NativeExactSsaReverseProof
open Aeneas Aeneas.Std Result ControlFlow native_guards exact_ssa exact_matvec exact_arithmetic
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof NativeExactSsaForwardProof NativeExactMatvecGraphProof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev zero : Pair := (0#u64,0#u64)
abbrev one : Pair := (4607182418800017408#u64,0#u64)

def edgePolicy (op : U8) (right : Bool) (a b seed : Pair) : Option Pair → Prop :=
  if op.val = 0 then binaryPolicy 0#u8 seed zero
  else if op.val = 1 then
    if right then binaryPolicy 1#u8 zero seed else binaryPolicy 0#u8 seed zero
  else if op.val = 2 then binaryPolicy 2#u8 seed (if right then a else b)
  else fun o => o=none

theorem edge_functional (op : U8) (right : Bool) (a b seed : Pair) :
    Functional (edgePolicy op right a b seed) := by
  unfold edgePolicy
  split
  · exact binary_functional _ _ _
  · split
    · split <;> exact binary_functional _ _ _
    · split
      · exact binary_functional _ _ _
      · intro r s hr hs; exact hr.trans hs.symm

theorem edge_spec (op : U8) (right : Bool) (a b seed : Pair) :
    edge op right a b seed ⦃ r => edgePolicy op right a b seed r ⦄ := by
  unfold edge
  by_cases h0 : op=0#u8
  · subst op; simpa [edgePolicy] using binary_policy 0#u8 seed zero
  · have h0' : op.val≠0 := by intro h; apply h0; exact UScalar.eq_of_val_eq h
    simp only [h0,ite_false]
    by_cases h1 : op=1#u8
    · subst op; cases right <;> simp only [ite_true,ite_false,Bool.false_eq_true,edgePolicy,show (1#u8).val=1 from rfl,one_ne_zero] <;> apply binary_policy
    · have h1' : op.val≠1 := by intro h; apply h1; exact UScalar.eq_of_val_eq h
      simp only [h1,ite_false]
      by_cases h2 : op=2#u8
      · subst op; cases right <;> simp only [ite_true,ite_false,Bool.false_eq_true,edgePolicy,show (2#u8).val=2 from rfl,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide] <;> apply binary_policy
      · have h2' : op.val≠2 := by intro h; apply h2; exact UScalar.eq_of_val_eq h
        simp [WP.spec_ok,edgePolicy,h0',h1',h2',h2]

/-- The order matters: a repeated operand sees the updated left adjoint. -/
def stepPolicy (t : List Pair) (n : Instruction) (k : Nat) (adj : List Pair) : Option (List Pair) → Prop :=
  if n.left.val < k ∧ n.right.val < k then
    RBind (edgePolicy n.op false t[n.left.val]! t[n.right.val]! adj[k]!) (fun l =>
    RBind (edgePolicy n.op true t[n.left.val]! t[n.right.val]! adj[k]!) (fun r =>
    RBind (binaryPolicy 0#u8 adj[n.left.val]! l) (fun u =>
      let upd := adj.set n.left.val u
      RBind (binaryPolicy 0#u8 upd[n.right.val]! r) (fun v => Return (upd.set n.right.val v)))))
  else fun o => o=none

theorem step_functional (t : List Pair) (n : Instruction) (k : Nat) (adj : List Pair) :
    Functional (stepPolicy t n k adj) := by
  unfold stepPolicy
  split
  · apply rbind_functional (edge_functional _ _ _ _ _); intro l
    apply rbind_functional (edge_functional _ _ _ _ _); intro r
    apply rbind_functional (binary_functional _ _ _); intro u
    apply rbind_functional (binary_functional _ _ _); intro v
    exact return_functional _
  · intro r s hr hs; exact hr.trans hs.symm

theorem step_length (t : List Pair) (n : Instruction) (k : Nat) (adj out : List Pair)
    (hp : stepPolicy t n k adj (some out)) : out.length = adj.length := by
  unfold stepPolicy at hp
  split at hp
  next h =>
    obtain ⟨l,hl,h⟩ := hp; cases l with
    | none => contradiction
    | some l =>
      obtain ⟨r,hr,h⟩ := h; cases r with
      | none => contradiction
      | some r =>
        obtain ⟨u,hu,h⟩ := h; cases u with
        | none => contradiction
        | some u =>
          obtain ⟨v,hv,h⟩ := h; cases v with
          | none => contradiction
          | some v =>
            have he : out=(adj.set n.left.val u).set n.right.val v := Option.some.inj h
            simp [he]
  next => contradiction

/-- Aeneas generic vector indexing specializes to the same checked index model. -/
theorem vec_read (v : Tape) (i : Usize) (h : i.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Pair) v i ⦃ p => p=v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  apply WP.spec_mono (alloc.vec.Vec.index_usize_spec v i h)
  intro p hp; simpa only [getElem!_pos v.val i.val (show i.val < v.val.length from h)] using hp

theorem vec_write (v : Tape) (i : Usize) (h : i.val < v.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Pair) v i ⦃ p => p.2 = v.set i ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  apply WP.spec_mono (alloc.vec.Vec.index_mut_usize_spec v i h)
  intro p hp; exact hp.2

theorem step_spec (t : Slice Pair) (n : Instruction) (k : Usize) (adj : Tape)
    (hk : k.val < t.length) (ha : adj.length = t.length) :
    reverse_step t n k adj ⦃ r => stepPolicy t.val n k.val adj.val (r.map (fun v=>v.val)) ⦄ := by
  unfold reverse_step
  split
  next h =>
    have hb : ¬ n.left.val < k.val := by scalar_tac
    simp [WP.spec_ok,stepPolicy,hb]
  next h =>
    have hl : n.left.val < k.val := by scalar_tac
    split
    next h =>
      have hb : ¬ n.right.val < k.val := by scalar_tac
      simp [WP.spec_ok,stepPolicy,hb]
    next h =>
      have hr : n.right.val < k.val := by scalar_tac
      have hlt : n.left.val < t.length := by omega
      have hrt : n.right.val < t.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec t n.left hlt)
      intro a h'a
      apply WP.spec_bind (Slice.index_usize_spec t n.right hrt)
      intro b h'b
      apply WP.spec_bind (vec_read adj k (by omega))
      intro seed hs
      simp only [stepPolicy,hl,hr,and_self,ite_true,getElem!_pos t.val n.left.val (show n.left.val < t.val.length from hlt),getElem!_pos t.val n.right.val (show n.right.val < t.val.length from hrt),← h'a,← h'b,← hs]
      apply WP.spec_bind (edge_spec n.op false a b seed)
      intro l h'l
      cases l with
      | none => exact (WP.spec_ok _).mpr ⟨none,h'l,rfl⟩
      | some l =>
        apply WP.spec_bind (edge_spec n.op true a b seed)
        intro r h'r
        cases r with
        | none => exact (WP.spec_ok _).mpr ⟨some l,h'l,none,h'r,rfl⟩
        | some r =>
          apply WP.spec_bind (vec_read adj n.left (by omega))
          intro av hav
          apply WP.spec_bind (binary_policy 0#u8 av l)
          intro u hu
          rw [hav] at hu
          cases u with
          | none => exact (WP.spec_ok _).mpr ⟨some l,h'l,some r,h'r,none,hu,rfl⟩
          | some u =>
            apply WP.spec_bind (vec_write adj n.left (by omega))
            intro back hb
            have hb' : (back.2 u).val=adj.val.set n.left.val u := by rw [hb]; exact alloc.vec.Vec.set_val_eq _ _ _
            have hbLen : (back.2 u).length=adj.length := by rw [hb]; simp
            apply WP.spec_bind (vec_read (back.2 u) n.right (by omega))
            intro bv hbv
            apply WP.spec_bind (binary_policy 0#u8 bv r)
            intro v hv
            rw [hbv,hb'] at hv
            cases v with
            | none => exact (WP.spec_ok _).mpr ⟨some l,h'l,some r,h'r,some u,hu,none,hv,rfl⟩
            | some v =>
              apply WP.spec_bind (vec_write (back.2 u) n.right (by omega))
              intro back' hb''
              have he : (back'.2 v).val=(adj.val.set n.left.val u).set n.right.val v := by rw [hb'']; rw [alloc.vec.Vec.set_val_eq,hb']
              exact (WP.spec_ok _).mpr ⟨some l,h'l,some r,h'r,some u,hu,some v,hv,congrArg some he⟩

def initial (n : Nat) : List Pair := (List.replicate n zero).set (n-1) one

theorem initial_length (n : Nat) : (initial n).length=n := by simp [initial]

theorem init_loop_spec (n : Usize) :
    initial_adj_loop n (alloc.vec.Vec.new Pair) 0#usize ⦃ r => r.val = List.replicate n.val zero ⦄ := by
  unfold initial_adj_loop
  apply loop.spec_decr_nat (fun p : Tape×Usize => n.val-p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.val = List.replicate p.2.val zero) _ _ _ ?_ ?_
  · rintro ⟨adj,k⟩ ⟨hk,ha⟩
    dsimp only at hk ha ⊢
    have hl : adj.length = k.val := by change adj.val.length = k.val; simp [ha]
    unfold initial_adj_loop.body
    split
    next h =>
      have hb : k.val < n.val := h
      apply WP.spec_bind (alloc.vec.Vec.push_spec adj zero (by scalar_tac))
      intro adj' ha'
      apply WP.spec_bind (Usize.add_spec (x:=k) (y:=1#usize) (by scalar_tac))
      intro j hj
      have he : j.val = k.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      refine ⟨⟨show j.val ≤ n.val from by omega,?_⟩,show n.val-j.val < n.val-k.val from by omega⟩
      rw [ha',ha,he,List.replicate_succ']
    next h =>
      have he : k.val = n.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [he] using ha)
  · simp

theorem initial_spec (n : Usize) : initial_adj n ⦃ r => r.val = initial n.val ⦄ := by
  unfold initial_adj
  apply WP.spec_bind (init_loop_spec n)
  intro adj ha
  have hl : adj.length = n.val := by change adj.val.length = n.val; simp [ha]
  split
  next h =>
    have hb : 0 < n.val := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x:=n) (y:=1#usize) (by scalar_tac))
    intro i hi
    have hi' : i.val = n.val-1 := hi.1
    apply WP.spec_bind (vec_write adj i (by omega))
    intro back hback
    apply (WP.spec_ok _).mpr
    rw [hback]
    change (adj.set i one).val=initial n.val
    have he : (adj.set i one).val=adj.val.set i.val one := by exact alloc.vec.Vec.set_val_eq _ _ _
    rw [he]
    rw [ha,hi']; rfl
  next h =>
    have hz : n.val = 0 := by scalar_tac
    exact (WP.spec_ok _).mpr (by simp [ha,hz,initial])

noncomputable def reversePrefix (t : List Pair) (c : Code) (inputs : Nat) : Nat → Option (List Pair) → Prop
  | 0 => Return (initial t.length)
  | s+1 => RBind (reversePrefix t c inputs s) (fun a =>
    let k := t.length-(s+1)
    stepPolicy t c.val[k-inputs]! k a)

theorem reverse_prefix_functional (t : List Pair) (c : Code) (inputs s : Nat) :
    Functional (reversePrefix t c inputs s) := by
  induction s with
  | zero => exact return_functional _
  | succ s ih => exact rbind_functional ih (fun a => step_functional _ _ _ a)

theorem reverse_prefix_length (t : List Pair) (c : Code) (inputs s : Nat) (a : List Pair)
    (hp : reversePrefix t c inputs s (some a)) : a.length = t.length := by
  induction s generalizing a with
  | zero => have he : a=initial t.length := Option.some.inj hp; simp [he,initial_length]
  | succ s ih =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some old => exact (step_length _ _ _ _ _ h).trans (ih old ho)

theorem reverse_prefix_failure (t : List Pair) (c : Code) (inputs s q : Nat) (h : s ≤ q)
    (hp : reversePrefix t c inputs s none) : reversePrefix t c inputs q none := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using hp
  | succ d ih =>
    change RBind (reversePrefix t c inputs (s+d)) _ none
    exact ⟨none,ih (by omega),rfl⟩

abbrev reverseValid (t : Slice Pair) (c : Code) (inputs : Nat) : Prop :=
  inputs+c.length = t.length ∧ 0 < t.length ∧ t.length ≤ cap

def reversePolicy (t : Slice Pair) (c : Code) (inputs : Nat) (r : Option Tape) : Prop :=
  if reverseValid t c inputs then reversePrefix t.val c inputs c.length (r.map (fun v=>v.val)) else r=none

theorem reverse_functional (t : Slice Pair) (c : Code) (inputs : Nat) : Functional (reversePolicy t c inputs) := by
  intro r s hr hs
  unfold reversePolicy at hr hs
  split at hr
  next hv =>
    simp only [ite_eq_left hv] at hs
    have h := reverse_prefix_functional t.val c inputs c.length _ _ hr hs
    cases r <;> cases s <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at h
    · rfl
    · exact congrArg some (alloc.vec.Vec.ext _ _ h)
  next hv => simp only [ite_eq_right hv] at hs; exact hr.trans hs.symm

theorem reverse_loop_spec (t : Slice Pair) (c : Code) (inputs : Usize) (adj : Tape)
    (hv : reverseValid t c inputs.val) (ha : adj.val = initial t.length) :
    reverse_loop t c inputs adj (Slice.len t) ⦃ r => reversePolicy t c inputs.val r ⦄ := by
  unfold reverse_loop
  apply loop.spec_decr_nat (fun p : Tape×Usize => p.2.val-inputs.val)
    (fun p => inputs.val ≤ p.2.val ∧ p.2.val ≤ t.length ∧ p.1.length = t.length ∧
      reversePrefix t.val c inputs.val (t.length-p.2.val) (some p.1.val)) _ _ _ ?_ ?_
  · rintro ⟨a,k⟩ ⟨hk,hkt,hlen,hp⟩
    dsimp only at hk hkt hlen hp ⊢
    unfold reverse_loop.body
    split
    next h =>
      have hb : inputs.val < k.val := h
      apply WP.spec_bind (Usize.sub_spec (x:=k) (y:=1#usize) (by scalar_tac))
      intro j hj
      have hj' : j.val = k.val-1 := hj.1
      apply WP.spec_bind (Usize.sub_spec (x:=j) (y:=inputs) (by omega))
      intro i hi
      have hi' : i.val = j.val-inputs.val := hi.1
      have hn : i.val < c.length := by obtain ⟨h,_,_⟩ := hv; omega
      apply WP.spec_bind (Slice.index_usize_spec c i hn)
      intro n hnode
      apply WP.spec_bind (step_spec t n j a (by omega) hlen)
      intro r hr
      have he : t.length-(t.length-k.val+1)=j.val := by omega
      have hstep : reversePrefix t.val c inputs.val (t.length-k.val+1) (r.map (fun v=>v.val)) := by
        change RBind (reversePrefix t.val c inputs.val (t.length-k.val)) _ _
        refine ⟨some a.val,hp,?_⟩
        dsimp only
        change stepPolicy t.val c.val[t.length-(t.length-k.val+1)-inputs.val]! (t.length-(t.length-k.val+1)) a.val _
        rw [he,←hi',getElem!_pos c.val _ hn,←hnode]
        exact hr
      cases r with
      | none =>
        apply (WP.spec_ok _).mpr
        simp only [reversePolicy,ite_eq_left hv,Option.map_none]
        exact reverse_prefix_failure _ _ _ _ _ (by obtain ⟨h,_,_⟩ := hv; omega) hstep
      | some out =>
        have hl : out.length = t.length := by exact reverse_prefix_length _ _ _ _ _ hstep
        apply (WP.spec_ok _).mpr
        have hs : t.length-j.val = t.length-k.val+1 := by omega
        refine ⟨⟨show inputs.val ≤ j.val from by omega,show j.val ≤ t.length from by omega,hl,?_⟩,show j.val-inputs.val < k.val-inputs.val from by omega⟩
        rw [hs]; exact hstep
    next h =>
      have he : t.length-k.val = c.length := by obtain ⟨h',_,_⟩ := hv; scalar_tac
      apply (WP.spec_ok _).mpr
      simp only [reversePolicy,ite_eq_left hv,Option.map_some]
      simpa only [he] using hp
  · have hl : adj.length = t.length := by change adj.val.length = t.length; simp [ha,initial_length]
    obtain ⟨h,_,_⟩ := hv
    refine ⟨show inputs.val ≤ t.length from by omega, by rfl,hl,?_⟩
    change reversePrefix t.val c inputs.val (t.length-t.length) (some adj.val)
    rw [Nat.sub_self,ha]
    rfl

theorem reverse_policy (t : Slice Pair) (c : Code) (inputs : Usize) :
    reverse t c inputs ⦃ r => reversePolicy t c inputs.val r ⦄ := by
  unfold reverse
  dsimp only
  split
  next h =>
    have hb : t.length < inputs.val := h
    have hn : ¬ reverseValid t c inputs.val := by unfold reverseValid; omega
    simp [WP.spec_ok,reversePolicy,hn]
  next h =>
    have hb : inputs.val ≤ t.length := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x:=Slice.len t) (y:=inputs) hb)
    intro i hi
    have hi' : i.val = t.length-inputs.val := hi.1
    split
    next h =>
      have hn : c.length≠i.val := by intro he; have he' : Slice.len c = i := UScalar.eq_of_val_eq he; simp [he'] at h
      have hn' : ¬ reverseValid t c inputs.val := by unfold reverseValid; omega
      simp [WP.spec_ok,reversePolicy,hn']
    next h =>
      have he : c.length = i.val := by scalar_tac
      apply WP.spec_bind (core.slice.Slice.is_empty_spec t)
      intro b hb'
      cases b with
      | true =>
        have hz : t.length = 0 := by simpa using hb'.symm
        have hn : ¬ reverseValid t c inputs.val := by unfold reverseValid; omega
        simp [WP.spec_ok,reversePolicy,hn]
      | false =>
        have hz : t.length≠0 := by simpa using hb'
        simp only [Bool.false_eq_true,ite_false]
        split
        next h =>
          have hc : cap < t.length := by have hh : MAX_NODES.val < (Slice.len t).val := h; simpa only [cap_value,Slice.len_val] using hh
          have hn : ¬ reverseValid t c inputs.val := by unfold reverseValid; omega
          simp [WP.spec_ok,reversePolicy,hn]
        next h =>
          have hc : t.length ≤ cap := by have : ¬ MAX_NODES.val < (Slice.len t).val := h; simpa only [cap_value,Slice.len_val,not_lt] using this
          apply WP.spec_bind (initial_spec (Slice.len t))
          intro adj ha
          exact reverse_loop_spec t c inputs adj ⟨by omega,by omega,hc⟩ ha

/-- All accepted reverse traces have the prescribed length and exact ordered policy. -/
def reversePost (t : Slice Pair) (c : Code) (inputs : Nat) (r : Option Tape) : Prop :=
  ∀ a, r = some a → reverseValid t c inputs ∧ a.length=t.length

theorem reverse_policy_value (t : Slice Pair) (c : Code) (inputs : Nat) (r : Option Tape)
    (hp : reversePolicy t c inputs r) : reversePost t c inputs r := by
  intro a ha; subst r
  unfold reversePolicy at hp
  split at hp
  next hv => exact ⟨hv,reverse_prefix_length _ _ _ _ _ hp⟩
  next => contradiction

theorem reverse_complete (t : Slice Pair) (c : Code) (inputs : Usize) :
    CompletePolicyRefinement (reverse t c inputs) (reversePolicy t c inputs.val) (reversePost t c inputs.val) := by
  apply complete_policy_refinement _ (reverse_functional t c inputs.val)
  exact WP.spec_mono (reverse_policy t c inputs) (fun r hr => ⟨hr,reverse_policy_value _ _ _ _ hr⟩)

end AxiomADResearch.NativeExactSsaReverseProof
