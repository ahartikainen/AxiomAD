import ExactSsa
import NativeExactMatvecGraphProof
import NativeExactMatvecDynamicCalculus

namespace AxiomADResearch.NativeExactSsaForwardProof
open Aeneas Aeneas.Std Result ControlFlow native_guards exact_ssa exact_matvec exact_arithmetic
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof NativeExactMatvecGraphProof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

instance : Inhabited Instruction := ⟨{op := 0#u8, left := 0#usize, right := 0#usize}⟩

abbrev Tape := alloc.vec.Vec Pair
abbrev Code := Slice Instruction
abbrev cap : Nat := 1048576
abbrev size (x : Words) (c : Code) := x.length+c.length

def binaryPolicy (op : U8) (a b : Pair) : Option Pair → Prop :=
  if op.val ≤ 2 then RBind (nodePolicy op a b) (fun z => Return (z.value,z.tangent))
  else fun o => o=none

theorem binary_functional (op : U8) (a b : Pair) : Functional (binaryPolicy op a b) := by
  unfold binaryPolicy
  split
  · exact rbind_functional (node_functional op a b) (fun _ => return_functional _)
  · intro r s hr hs; exact hr.trans hs.symm

theorem binary_policy (op : U8) (a b : Pair) : binary op a b ⦃ r => binaryPolicy op a b r ⦄ := by
  unfold binary
  split
  next h =>
    have he : op.val = 0 := by scalar_tac
    have hb : op.val ≤ 2 := by omega
    simp only [binaryPolicy,ite_eq_left hb,nodePolicy,he,ite_true]
    apply WP.spec_bind (add_policy_spec a.1 b.1 a.2 b.2)
    intro o ho
    cases o with
    | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
    | some z => exact (WP.spec_ok _).mpr ⟨some z,ho,rfl⟩
  next h =>
    have he : op.val≠0 := by scalar_tac
    split
    next h' =>
      have he' : op.val = 1 := by scalar_tac
      have hb : op.val ≤ 2 := by omega
      simp only [binaryPolicy,ite_eq_left hb,nodePolicy,he,ite_false,he',ite_true]
      apply WP.spec_bind (sub_policy_spec a.1 b.1 a.2 b.2)
      intro o ho
      cases o with
      | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
      | some z => exact (WP.spec_ok _).mpr ⟨some z,ho,rfl⟩
    next h' =>
      have he' : op.val≠1 := by scalar_tac
      split
      next h'' =>
        have he'' : op.val = 2 := by scalar_tac
        have hb : op.val ≤ 2 := by omega
        simp only [binaryPolicy,ite_eq_left hb,nodePolicy,he,ite_false,he']
        apply WP.spec_bind (mul_policy_spec a.1 b.1 a.2 b.2)
        intro o ho
        cases o with
        | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
        | some z => exact (WP.spec_ok _).mpr ⟨some z,ho,rfl⟩
      next h'' =>
        have he'' : op.val≠2 := by scalar_tac
        have hb : ¬ op.val ≤ 2 := by omega
        simp [WP.spec_ok,binaryPolicy,hb]

/-- Independent chronological policy, indexed over natural numbers. -/
def nextPolicy (x : Words) (c : Code) (t : List Pair) (i : Nat) : Option Pair → Prop :=
  if i < x.length then binaryPolicy 0#u8 (x.val[i]!.value,x.val[i]!.direction) (0#u64,0#u64)
  else let n := c.val[i-x.length]!
       if n.left.val < i ∧ n.right.val < i then binaryPolicy n.op t[n.left.val]! t[n.right.val]!
       else fun r => r=none

theorem next_functional (x : Words) (c : Code) (t : List Pair) (i : Nat) :
    Functional (nextPolicy x c t i) := by
  unfold nextPolicy
  split
  · exact binary_functional _ _ _
  · dsimp only
    split
    · exact binary_functional _ _ _
    · intro r s hr hs; exact hr.trans hs.symm

theorem next_spec (x : Words) (c : Code) (t : Slice Pair) (i : Usize)
    (hi : i.val < size x c) (ht : t.length = i.val) : next x c t i ⦃ r => nextPolicy x c t.val i.val r ⦄ := by
  unfold next
  dsimp only
  split
  next h =>
    have hb : i.val < x.length := h
    apply WP.spec_bind (Slice.index_usize_spec x i hb)
    intro a ha
    apply WP.spec_mono (binary_policy 0#u8 (a.value,a.direction) (0#u64,0#u64))
    intro r hr
    simpa only [nextPolicy,ite_eq_left hb,getElem!_pos x.val i.val (show i.val < x.val.length from hb),← ha] using hr
  next h =>
    have hb : x.length ≤ i.val := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x:=i) (y:=Slice.len x) hb)
    intro j hj
    have hj' : j.val = i.val-x.length := hj.1
    have hbound : j.val < c.length := by unfold size at hi; omega
    apply WP.spec_bind (Slice.index_usize_spec c j hbound)
    intro n hn
    have he : c.val[i.val-x.length]! = n := by
      rw [← hj',getElem!_pos c.val j.val (show j.val < c.val.length from hbound),← hn]
    simp only [nextPolicy,ite_eq_right (not_lt.mpr hb),he]
    split
    next h =>
      have hl : ¬ n.left.val < i.val := by scalar_tac
      simp [WP.spec_ok,hl]
    next h =>
      have hl : n.left.val < i.val := by scalar_tac
      split
      next h' =>
        have hr : ¬ n.right.val < i.val := by scalar_tac
        simp [WP.spec_ok,hr]
      next h' =>
        have hr : n.right.val < i.val := by scalar_tac
        have hl' : n.left.val < t.length := by omega
        have hr' : n.right.val < t.length := by omega
        apply WP.spec_bind (Slice.index_usize_spec t n.left hl')
        intro a ha
        apply WP.spec_bind (Slice.index_usize_spec t n.right hr')
        intro b hb'
        simpa only [hl,hr,and_self,ite_true,getElem!_pos t.val n.left.val (show n.left.val < t.val.length from hl'),getElem!_pos t.val n.right.val (show n.right.val < t.val.length from hr'),← ha,← hb'] using binary_policy n.op a b

noncomputable def forwardPrefix (x : Words) (c : Code) : Nat → Option (List Pair) → Prop
  | 0 => Return []
  | i+1 => RBind (forwardPrefix x c i) (fun t => RBind (nextPolicy x c t i) (fun p => Return (t++[p])))

theorem prefix_functional (x : Words) (c : Code) (i : Nat) : Functional (forwardPrefix x c i) := by
  induction i with
  | zero => exact return_functional _
  | succ i ih => exact rbind_functional ih (fun t => rbind_functional (next_functional x c t i) (fun _ => return_functional _))

theorem prefix_length (x : Words) (c : Code) (i : Nat) (t : List Pair) (hp : forwardPrefix x c i (some t)) : t.length = i := by
  induction i generalizing t with
  | zero => have he : some t=some [] := hp; simp [Option.some.inj he]
  | succ i ih =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some u =>
      obtain ⟨p,hp',he⟩ := h
      cases p with
      | none => contradiction
      | some z =>
        have ht : t=u++[z] := Option.some.inj he
        simp [ht,ih u ho]

theorem prefix_failure (x : Words) (c : Code) (i j : Nat) (h : i ≤ j) (hp : forwardPrefix x c i none) : forwardPrefix x c j none := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using hp
  | succ d ih =>
    change RBind (forwardPrefix x c (i+d)) _ none
    exact ⟨none,ih (by omega),rfl⟩

abbrev valid (x : Words) (c : Code) : Prop := 0 < size x c ∧ size x c ≤ cap

def forwardPolicy (x : Words) (c : Code) (o : Option Tape) : Prop :=
  if valid x c then forwardPrefix x c (size x c) (o.map (fun v => v.val)) else o=none

theorem forward_functional (x : Words) (c : Code) : Functional (forwardPolicy x c) := by
  intro r s hr hs
  unfold forwardPolicy at hr hs
  split at hr
  next hv =>
    simp only [ite_eq_left hv] at hs
    have h := prefix_functional x c (size x c) _ _ hr hs
    cases r <;> cases s <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at h <;> first | rfl | exact congrArg some (alloc.vec.Vec.ext _ _ h)
  next hv => simp only [ite_eq_right hv] at hs; exact hr.trans hs.symm

theorem forward_loop_spec (x : Words) (c : Code) (total : Usize) (hv : valid x c) (hn : total.val = size x c) :
    exact_ssa_forward_loop x c total (alloc.vec.Vec.new Pair) 0#usize ⦃ r => forwardPolicy x c r ⦄ := by
  unfold exact_ssa_forward_loop
  apply loop.spec_decr_nat (fun p : Tape × Usize => total.val-p.2.val)
    (fun p => p.2.val ≤ total.val ∧ p.1.length = p.2.val ∧ forwardPrefix x c p.2.val (some p.1.val)) _ _ _ ?_ ?_
  · rintro ⟨t,i⟩ ⟨hi,hlen,hp⟩
    dsimp only at hi hlen hp ⊢
    change t.val.length = i.val at hlen
    unfold exact_ssa_forward_loop.body
    split
    next h =>
      have hb : i.val < total.val := h
      have hd : (alloc.vec.Vec.deref t).val=t.val := by simp [alloc.vec.Vec.deref,Slice.from_val]
      have hdlen : (alloc.vec.Vec.deref t).length=i.val := by change (alloc.vec.Vec.deref t).val.length=i.val; rw [hd,hlen]
      apply WP.spec_bind (next_spec x c (alloc.vec.Vec.deref t) i (by omega) hdlen)
      intro o ho
      rw [hd] at ho
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        simp only [forwardPolicy,ite_eq_left hv,Option.map_none]
        exact prefix_failure x c (i.val+1) (size x c) (by omega) ⟨some t.val,hp,none,ho,rfl⟩
      | some p =>
        apply WP.spec_bind (alloc.vec.Vec.push_spec t p (by scalar_tac))
        intro t' ht'
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
        intro j hj
        have hj' : j.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · change t'.val.length = j.val
          rw [ht',List.length_append,List.length_singleton,hlen,hj']
        · rw [hj']
          exact ⟨some t.val,hp,some p,ho,congrArg some ht'⟩
    next h =>
      have he : i.val = total.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      simp only [forwardPolicy,ite_eq_left hv,Option.map_some]
      simpa only [he,hn] using hp
  · simp [forwardPrefix,Return]

theorem cap_value : MAX_NODES.val = cap := by simp [cap,MAX_NODES]

theorem forward_policy (x : Words) (c : Code) : exact_ssa_forward x c ⦃ r => forwardPolicy x c r ⦄ := by
  unfold exact_ssa_forward
  dsimp only
  split
  next h =>
    have hb : cap < x.length := by change MAX_NODES.val < (Slice.len x).val at h; simpa only [Slice.len_val,cap_value] using h
    have hn : ¬ valid x c := by unfold valid size; omega
    simp [WP.spec_ok,forwardPolicy,hn]
  next h =>
    have hx : x.length ≤ cap := by have : ¬ MAX_NODES.val < (Slice.len x).val := h; simpa only [Slice.len_val,cap_value,not_lt] using this
    split
    next h =>
      have hb : cap < c.length := by change MAX_NODES.val < (Slice.len c).val at h; simpa only [Slice.len_val,cap_value] using h
      have hn : ¬ valid x c := by unfold valid size; omega
      simp [WP.spec_ok,forwardPolicy,hn]
    next h =>
      have hc : c.length ≤ cap := by have : ¬ MAX_NODES.val < (Slice.len c).val := h; simpa only [Slice.len_val,cap_value,not_lt] using this
      have hmax : 2097152 ≤ Usize.max := by
        rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
      apply WP.spec_bind (Usize.add_spec (x:=Slice.len x) (y:=Slice.len c) (by unfold cap at hx hc; scalar_tac))
      intro total ht
      have ht' : total.val = size x c := ht
      split
      next h =>
        have hz : total.val = 0 := by scalar_tac
        have hn : ¬ valid x c := by unfold valid; omega
        simp [WP.spec_ok,forwardPolicy,hn]
      next h =>
        have hp : 0 < total.val := by scalar_tac
        split
        next h' =>
          have hb : cap < total.val := by change MAX_NODES.val < total.val at h'; simpa only [cap_value] using h'
          have hn : ¬ valid x c := by unfold valid; omega
          simp [WP.spec_ok,forwardPolicy,hn]
        next h' =>
          have hb : total.val ≤ cap := by have : ¬ MAX_NODES.val < total.val := h'; simpa only [cap_value,not_lt] using this
          exact forward_loop_spec x c total ⟨by omega,by omega⟩ ht'

/-- A trace CurveMatches exact real evaluation along a single line of inputs. -/
def CurveMatches (p : Pair) (f : ℝ → ℝ) : Prop :=
  ∃ u du : ℚ, wordDecode p.1 = some u ∧ wordDecode p.2 = some du ∧ f 0=(u:ℝ) ∧ HasDerivAt f (du:ℝ) 0

noncomputable def inputCurve (a : ActiveWord) (t : ℝ) : ℝ :=
  ((wordDecode a.value).getD 0 : ℝ)+t*((wordDecode a.direction).getD 0 : ℝ)

noncomputable def curvePrefix (x : Words) (c : Code) : Nat → List (ℝ → ℝ)
  | 0 => []
  | i+1 =>
    let t := curvePrefix x c i
    if i < x.length then t++[inputCurve x.val[i]!]
    else let n := c.val[i-x.length]!
         t++[fun s => realNode n.op.val (t[n.left.val]! s) (t[n.right.val]! s)]

theorem binary_matches (op : U8) (a b z : Pair) (f g : ℝ→ℝ)
    (ha : CurveMatches a f) (hb : CurveMatches b g) (hp : binaryPolicy op a b (some z)) :
    CurveMatches z (fun t => realNode op.val (f t) (g t)) := by
  obtain ⟨u,du,hu,hdu,hf,hd⟩ := ha
  obtain ⟨v,dv,hv,hdv,hg,he⟩ := hb
  unfold binaryPolicy at hp
  split at hp
  next =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some j =>
      have hz : z=(j.value,j.tangent) := Option.some.inj h
      subst z
      have hj := node_value op a b j u v du dv hu hv hdu hdv ho
      have hc := graph_calculus op.val f g u v du dv hf hg hd he
      exact ⟨_,_,hj.1,hj.2,hc.1.symm,hc.2⟩
  next => contradiction

theorem input_matches (a : ActiveWord) (z : Pair)
    (hp : binaryPolicy 0#u8 (a.value,a.direction) (0#u64,0#u64) (some z)) : CurveMatches z (inputCurve a) := by
  simp only [binaryPolicy,nodePolicy,show (0#u8).val=0 from rfl, Nat.zero_le,ite_true] at hp
  obtain ⟨o,ho,h⟩ := hp
  cases o with
  | none => contradiction
  | some j =>
    have hz : z=(j.value,j.tangent) := Option.some.inj h
    subst z
    obtain ⟨u,v,du,dv,hu,hv,hdu,hdv,_,hr,_⟩ :=
      (add_complete_refinement a.value 0#u64 a.direction 0#u64).2.2.2 _ ho j rfl
    have hv' : v=0 := Option.some.inj (hv.symm.trans decode_zero)
    have hdv' : dv=0 := Option.some.inj (hdv.symm.trans decode_zero)
    subst v; subst dv
    refine ⟨u,du,?_,?_,?_,?_⟩
    · simpa [addModel] using hr.1
    · simpa [addModel] using hr.2.1
    · simp [inputCurve,hu,hdu]
    · unfold inputCurve
      rw [hu,hdu]
      exact NativeExactMatvecDynamicCalculus.line_derivative (u:ℝ) (du:ℝ) 0

theorem curve_length (x : Words) (c : Code) (i : Nat) : (curvePrefix x c i).length=i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [curvePrefix]; split <;> simp [ih]

theorem prefix_matches (x : Words) (c : Code) (i : Nat) (t : List Pair) (hp : forwardPrefix x c i (some t)) :
    ∀ k < i, CurveMatches t[k]! (curvePrefix x c i)[k]! := by
  induction i generalizing t with
  | zero => intro k hk; omega
  | succ i ih =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some u =>
      obtain ⟨p,hp',he⟩ := h
      cases p with
      | none => contradiction
      | some z =>
        have ht : t=u++[z] := Option.some.inj he
        subst t
        have hl := prefix_length x c i u ho
        have hc := curve_length x c i
        intro k hk
        by_cases hb : k < i
        · rw [List.getElem!_append_left _ _ _ (by omega)]
          simp only [curvePrefix]
          split <;> rw [List.getElem!_append_left _ _ _ (by omega)] <;> exact ih u ho k hb
        · have he : k=i := by omega
          subst k
          rw [List.getElem!_append_right _ _ _ (by omega)]
          simp only [hl,Nat.sub_self,List.getElem!_cons_zero]
          unfold nextPolicy at hp'
          simp only [curvePrefix]
          split at hp'
          next h =>
            simp only [ite_eq_left h]
            rw [List.getElem!_append_right _ _ _ (by omega)]
            simp only [hc,Nat.sub_self,List.getElem!_cons_zero]
            exact input_matches _ z hp'
          next h =>
            simp only [ite_eq_right h]
            dsimp only at hp' ⊢
            rw [List.getElem!_append_right _ _ _ (by omega)]
            simp only [hc,Nat.sub_self,List.getElem!_cons_zero]
            split at hp'
            next hb => exact binary_matches _ _ _ _ _ _ (ih u ho _ hb.1) (ih u ho _ hb.2) hp'
            next => contradiction

def forwardPost (x : Words) (c : Code) (o : Option Tape) : Prop :=
  ∀ t, o=some t → valid x c ∧ t.length = size x c ∧
    ∀ k < size x c, CurveMatches t.val[k]! (curvePrefix x c (size x c))[k]!

theorem forward_policy_value (x : Words) (c : Code) (o : Option Tape) (hp : forwardPolicy x c o) : forwardPost x c o := by
  intro t ht; subst o
  unfold forwardPolicy at hp
  split at hp
  next hv => exact ⟨hv,prefix_length x c _ _ hp,prefix_matches x c _ _ hp⟩
  next => contradiction

theorem forward_complete (x : Words) (c : Code) :
    CompletePolicyRefinement (exact_ssa_forward x c) (forwardPolicy x c) (forwardPost x c) := by
  apply complete_policy_refinement _ (forward_functional x c)
  exact WP.spec_mono (forward_policy x c) (fun r hr => ⟨hr,forward_policy_value x c r hr⟩)

end AxiomADResearch.NativeExactSsaForwardProof
