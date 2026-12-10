import NativeExactSsaReverseProof

namespace AxiomADResearch.NativeExactSsaSeedProof
open Aeneas Aeneas.Std Result native_guards exact_ssa exact_matvec exact_arithmetic
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof NativeExactSsaForwardProof NativeExactSsaReverseProof NativeExactMatvecGraphProof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

noncomputable def edgeCurve (op : Nat) (right : Bool) (a b s : ℝ → ℝ) : ℝ → ℝ :=
  if op = 0 then s else if op = 1 then (if right then fun t => -s t else s)
  else fun t => s t * (if right then a t else b t)

theorem zero_curve : CurveMatches zero (fun _ => 0) := by
  exact ⟨0,0,decode_zero,decode_zero,by norm_num,by simpa using hasDerivAt_const (0:ℝ) (0:ℝ)⟩

theorem one_curve : CurveMatches one (fun _ => 1) := by
  exact ⟨1,0,by simpa [ONE] using decode_one,decode_zero,by norm_num,by simpa using hasDerivAt_const (0:ℝ) (1:ℝ)⟩

theorem edge_matches (op : U8) (right : Bool) (a b seed z : Pair) (f g s : ℝ → ℝ)
    (ha : CurveMatches a f) (hb : CurveMatches b g) (hs : CurveMatches seed s)
    (hp : edgePolicy op right a b seed (some z)) : CurveMatches z (edgeCurve op.val right f g s) := by
  unfold edgePolicy at hp
  unfold edgeCurve
  split at hp
  next h =>
    simp only [h,ite_true]
    simpa [realNode] using binary_matches 0#u8 seed zero z s (fun _ => 0) hs zero_curve hp
  next h =>
    simp only [ite_eq_right h]
    split at hp
    next h' =>
      simp only [h',ite_true]
      cases right with
      | false => simpa [realNode] using binary_matches 0#u8 seed zero z s (fun _ => 0) hs zero_curve hp
      | true => simpa [realNode] using binary_matches 1#u8 zero seed z (fun _ => 0) s zero_curve hs hp
    next h' =>
      simp only [ite_eq_right h']
      split at hp
      next =>
        cases right with
        | false => simpa [realNode] using binary_matches 2#u8 seed b z s g hs hb hp
        | true => simpa [realNode] using binary_matches 2#u8 seed a z s f hs ha hp
      next => contradiction

/-- The real recurrence uses independent mathematical functions, not the native
    word evaluator, and accumulates the two edges in their documented order. -/
noncomputable def curveStep (t : List (ℝ → ℝ)) (n : Instruction) (k : Nat) (a : List (ℝ → ℝ)) :=
  let l := n.left.val
  let r := n.right.val
  let s := a[k]!
  let left := edgeCurve n.op.val false t[l]! t[r]! s
  let right := edgeCurve n.op.val true t[l]! t[r]! s
  let u := a.set l (fun z => a[l]! z+left z)
  u.set r (fun z => u[r]! z+right z)

noncomputable def reverseCurves (t : List (ℝ→ℝ)) (c : Code) (inputs : Nat) : Nat → List (ℝ→ℝ)
  | 0 => (List.replicate t.length (fun _ => 0)).set (t.length-1) (fun _ => 1)
  | s+1 => let k := t.length-(s+1)
           curveStep t c.val[k-inputs]! k (reverseCurves t c inputs s)

def ListMatches (p : List Pair) (f : List (ℝ→ℝ)) : Prop :=
  p.length=f.length ∧ ∀ i < p.length, CurveMatches p[i]! f[i]!

theorem list_matches_set (p : List Pair) (f : List (ℝ→ℝ)) (i : Nat) (z : Pair) (g : ℝ→ℝ)
    (hm : ListMatches p f) (hz : CurveMatches z g) : ListMatches (p.set i z) (f.set i g) := by
  refine ⟨by simpa using hm.1,?_⟩
  intro j hj
  have hp : j < p.length := by simpa using hj
  have hf : j < f.length := by rw [←hm.1]; exact hp
  have hp' : j < (p.set i z).length := by simpa using hp
  have hf' : j < (f.set i g).length := by simpa using hf
  rw [getElem!_pos (p.set i z) j hp',getElem!_pos (f.set i g) j hf']
  by_cases he : j=i
  · subst j; simpa using hz
  · rw [List.getElem_set_ne (Ne.symm he), List.getElem_set_ne (Ne.symm he)]
    simpa only [getElem!_pos p j hp,getElem!_pos f j hf] using hm.2 j hp

theorem initial_matches (n : Nat) : ListMatches (initial n)
    ((List.replicate n (fun _ : ℝ => (0:ℝ))).set (n-1) (fun _ => 1)) := by
  apply list_matches_set
  · refine ⟨by simp,?_⟩
    intro i hi
    have hb : i < n := by simpa using hi
    rw [getElem!_pos (List.replicate n zero) i hi,getElem!_pos (List.replicate n (fun _ : ℝ => (0:ℝ))) i (by simpa using hb)]
    simpa using zero_curve
  · exact one_curve

theorem step_matches (t a out : List Pair) (f g : List (ℝ→ℝ)) (n : Instruction) (k : Nat)
    (ht : ListMatches t f) (ha : ListMatches a g) (he : a.length=t.length) (hk : k < t.length)
    (hp : NativeExactSsaReverseProof.stepPolicy t n k a (some out)) : ListMatches out (curveStep f n k g) := by
  unfold NativeExactSsaReverseProof.stepPolicy at hp
  split at hp
  next hb =>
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
            have eq : out=(a.set n.left.val u).set n.right.val v := Option.some.inj h
            subst out
            have hl' : n.left.val < t.length := by omega
            have hr' : n.right.val < t.length := by omega
            have hl'' : n.left.val < a.length := by omega
            have hseed : k < a.length := by omega
            have ml := edge_matches _ _ _ _ _ _ _ _ _ (ht.2 _ hl') (ht.2 _ hr') (ha.2 _ hseed) hl
            have mr := edge_matches _ _ _ _ _ _ _ _ _ (ht.2 _ hl') (ht.2 _ hr') (ha.2 _ hseed) hr
            have mu := binary_matches 0#u8 _ _ u _ _ (ha.2 _ hl'') ml hu
            have hu' : ListMatches (a.set n.left.val u)
              (g.set n.left.val (fun z => g[n.left.val]! z+edgeCurve n.op.val false f[n.left.val]! f[n.right.val]! g[k]! z)) := by
              apply list_matches_set a g n.left.val u _ ha
              simpa [realNode] using mu
            have hr'' : n.right.val < (a.set n.left.val u).length := by simp; omega
            have mv := binary_matches 0#u8 _ _ v _ _ (hu'.2 _ hr'') mr hv
            unfold curveStep
            apply list_matches_set _ _ _ _ _ hu'
            simpa [realNode] using mv
  next => contradiction

theorem reverse_prefix_matches (t : List Pair) (f : List (ℝ→ℝ)) (c : Code) (inputs s : Nat)
    (ht : ListMatches t f) (hs : s ≤ t.length) (a : List Pair)
    (hp : reversePrefix t c inputs s (some a)) : ListMatches a (reverseCurves f c inputs s) := by
  induction s generalizing a with
  | zero =>
    have he : a=initial t.length := Option.some.inj hp
    subst a
    simpa only [reverseCurves,←ht.1] using initial_matches t.length
  | succ s ih =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some old =>
      have hm := ih (by omega) old ho
      have hl := reverse_prefix_length t c inputs s old ho
      have hk : t.length-(s+1) < t.length := by omega
      have hh := step_matches t old a f _ _ _ ht hm hl hk h
      simpa only [reverseCurves,←ht.1] using hh

def adPolicy (x : Words) (c : Code) : Option (Tape×Tape) → Prop :=
  RBind (forwardPolicy x c) (fun t => RBind (reversePolicy (alloc.vec.Vec.deref t) c x.length) (fun a => Return (t,a)))

theorem ad_functional (x : Words) (c : Code) : Functional (adPolicy x c) := by
  apply rbind_functional (forward_functional x c); intro t
  exact rbind_functional (reverse_functional _ _ _) (fun _ => return_functional _)

theorem ad_policy (x : Words) (c : Code) : exact_ssa_ad x c ⦃ r => adPolicy x c r ⦄ := by
  unfold exact_ssa_ad
  apply WP.spec_bind (forward_policy x c)
  intro t ht
  cases t with
  | none => exact (WP.spec_ok _).mpr ⟨none,ht,rfl⟩
  | some t =>
    apply WP.spec_bind (reverse_policy (alloc.vec.Vec.deref t) c (Slice.len x))
    intro a ha
    cases a with
    | none => exact (WP.spec_ok _).mpr ⟨some t,ht,none,ha,rfl⟩
    | some a => exact (WP.spec_ok _).mpr ⟨some t,ht,some a,ha,rfl⟩

def adPost (x : Words) (c : Code) (o : Option (Tape×Tape)) : Prop :=
  ∀ t a, o=some (t,a) → valid x c ∧ t.length=size x c ∧ a.length=t.length ∧
    ListMatches t.val (curvePrefix x c (size x c)) ∧
    ListMatches a.val (reverseCurves (curvePrefix x c (size x c)) c x.length c.length)

theorem ad_policy_value (x : Words) (c : Code) (o : Option (Tape×Tape)) (hp : adPolicy x c o) : adPost x c o := by
  intro t a he; subst o
  obtain ⟨ft,hft,hr⟩ := hp
  cases ft with
  | none => contradiction
  | some ft =>
    obtain ⟨ra,hra,hr⟩ := hr
    cases ra with
    | none => contradiction
    | some ra =>
      have eq : (t,a)=(ft,ra) := Option.some.inj hr
      have he1 := (Prod.mk.inj eq).1
      have he2 := (Prod.mk.inj eq).2
      subst t; subst a
      obtain ⟨hv,hlen,hm⟩ := forward_policy_value x c _ hft ft rfl
      have hm' : ListMatches ft.val (curvePrefix x c (size x c)) := by
        refine ⟨?_,?_⟩
        · rw [curve_length]; exact hlen
        · intro i hi; exact hm i (by rw [←hlen]; exact hi)
      have hd : (alloc.vec.Vec.deref ft).val=ft.val := by simp [alloc.vec.Vec.deref,Slice.from_val]
      unfold reversePolicy at hra
      split at hra
      next hv' =>
        rw [hd] at hra
        have hl := reverse_prefix_length ft.val c x.length c.length ra.val hra
        have hs : c.length ≤ ft.val.length := by change ft.val.length=x.length+c.length at hlen; omega
        exact ⟨hv,hlen,hl,hm',reverse_prefix_matches _ _ _ _ _ hm' hs _ hra⟩
      next => contradiction

theorem ad_complete (x : Words) (c : Code) :
    CompletePolicyRefinement (exact_ssa_ad x c) (adPolicy x c) (adPost x c) := by
  apply complete_policy_refinement _ (ad_functional x c)
  exact WP.spec_mono (ad_policy x c) (fun r hr => ⟨hr,ad_policy_value x c r hr⟩)

end AxiomADResearch.NativeExactSsaSeedProof
