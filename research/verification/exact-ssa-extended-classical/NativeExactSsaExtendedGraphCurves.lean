import NativeExactSsaExtendedAdmission
import NativeExactSsaExtendedCurves

namespace AxiomADResearch.NativeExactSsaExtendedGraphCurves
open Aeneas Aeneas.Std Result native_guards
open NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof (Pair)
open NativeExactMatvecProof (Words)
open NativeExactSsaForwardProof (CurveMatches Tape binary_matches input_matches inputCurve)
open NativeExactMatvecGraphProof (realNode)
open NativeExactSsaReverseProof (zero initial initial_length)
open NativeExactSsaSeedProof (ListMatches list_matches_set initial_matches)
open NativeExactSsaExtendedTraversal NativeExactSsaExtendedReverse NativeExactSsaExtendedAdmission
open NativeExactSsaExtendedEdges NativeExactSsaExtendedCurves NativeExactSsaExtendedCalculus
open exact_ssa_extended (Edge Edges Instruction)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem matches_append (p : List Pair) (f : List Curve) (z : Pair) (g : Curve)
    (hm : ListMatches p f) (hz : CurveMatches z g) : ListMatches (p++[z]) (f++[g]) := by
  refine ⟨by simp [hm.1],?_⟩
  intro j hj
  by_cases hb : j<p.length
  · rw [List.getElem!_append_left _ _ _ hb,List.getElem!_append_left _ _ _ (by rw [←hm.1]; exact hb)]
    exact hm.2 j hb
  · have he : j=p.length := by simp at hj; omega
    subst j
    rw [List.getElem!_append_right _ _ _ (by omega),List.getElem!_append_right _ _ _ (by rw [←hm.1])]
    simpa [hm.1] using hz

noncomputable def inputCurves (f : Nat→Curve) : Nat → List Curve := Nat.rec [] (fun i a => a++[f i])

theorem input_prefix_matches (x : Words) (n : Nat) (tr : List Pair) (hp : inputPrefix x n (some tr)) :
    ListMatches tr (inputCurves (fun i=>inputCurve x.val[i]!) n) := by
  induction n generalizing tr with
  | zero => have he : tr=[] := Option.some.inj hp; simp [he,ListMatches,inputCurves]
  | succ n ih =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some a =>
      obtain ⟨p,hp',h⟩ := h
      cases p with
      | none => contradiction
      | some z =>
        have he : tr=a++[z] := Option.some.inj h
        subst tr
        exact matches_append _ _ _ _ (ih _ ho) (input_matches _ _ hp')

abbrev RealForward := List Curve × List (List RealEdge)
noncomputable def realForward (base : List Curve) (c : Code) : Nat → RealForward :=
  Nat.rec (base,[]) (fun i a => let n:=c.val[i]!; let f:=fun j=>a.1[j]!;
    (a.1++[value n f],a.2++[coefficients n f]))

def EdgeTapeMatches (p : List Edges) (f : List (List RealEdge)) : Prop :=
  List.Forall₂ (fun e r => List.Forall₂ EdgeMatches (edgeList e) r) p f

def ForwardMatches (p : Forward) (f : RealForward) : Prop := ListMatches p.1 f.1 ∧ EdgeTapeMatches p.2 f.2

theorem forward_prefix_matches (tr : List Pair) (f : List Curve) (c : Code) (n : Nat) (out : Forward)
    (hm : ListMatches tr f) (hp : forwardPrefix tr c n (some out)) : ForwardMatches out (realForward f c n) := by
  induction n generalizing out with
  | zero =>
    have he : out=(tr,[]) := Option.some.inj hp
    subst out; exact ⟨hm,.nil⟩
  | succ n ih =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some a =>
      obtain ⟨p,hp',h⟩ := h
      cases p with
      | none => contradiction
      | some z =>
        have he : out=(a.1++[z.pair],a.2++[z.edges]) := Option.some.inj h
        subst out
        have ha := ih a ho
        have hz := local_matches a.1 (realForward f c n).1 _ z ha.1 hp'
        exact ⟨matches_append _ _ _ _ ha.1 hz.2.2.1,List.rel_append ha.2 (.cons hz.2.2.2 .nil)⟩

/-- The ordered native product/addition is the derivative of the real
    seed times coefficient, accumulated into the same shared coordinate. -/
theorem accumulation_matches (a out : List Pair) (f : List Curve) (e : Edge) (r : RealEdge)
    (seed : Pair) (g : Curve) (hm : ListMatches a f) (he : EdgeMatches e r)
    (hs : CurveMatches seed g) (hp : accumulation a e seed (some out)) : ListMatches out (accumulateCurve f g r) := by
  obtain ⟨p,hp',h⟩ := hp
  cases p with
  | none => contradiction
  | some z =>
    change (if e.target.val<a.length then RBind (NativeExactSsaForwardProof.binaryPolicy 0#u8 a[e.target.val]! z) (fun p=>Return (a.set e.target.val p)) else fun o=>o=none) (some out) at h
    split at h
    next hb =>
      obtain ⟨q,hq,h⟩ := h
      cases q with
      | none => contradiction
      | some w =>
        have he' : out=a.set e.target.val w := Option.some.inj h
        subst out
        have hprod := binary_matches 2#u8 seed e.coefficient z g r.2 hs he.2 hp'
        have hsum := binary_matches 0#u8 _ _ w f[e.target.val]! (fun s=>g s*r.2 s) (hm.2 _ hb) (by simpa [realNode] using hprod) hq
        unfold accumulateCurve
        rw [←he.1]
        exact list_matches_set _ _ _ _ _ hm (by simpa [realNode] using hsum)
    next => contradiction

/-- The same seed is used on every edge; aliasing changes the accumulating
    list, not the saved seed. -/
theorem optional_matches (a out : List Pair) (f : List Curve) (e : Option Edge) (r : List RealEdge)
    (seed : Pair) (g : Curve) (hm : ListMatches a f) (he : List.Forall₂ EdgeMatches e.toList r)
    (hs : CurveMatches seed g) (hp : optionalEdge a e seed (some out)) : ListMatches out (foldEdges f g r) := by
  cases e with
  | none =>
    cases he
    have he' : out=a := Option.some.inj hp
    subst out; exact hm
  | some e =>
    cases he with
    | cons h ht =>
      cases ht
      exact accumulation_matches _ _ _ _ _ _ _ hm h hs hp

theorem split_edges (p q : List Edge) (r : List RealEdge) (h : List.Forall₂ EdgeMatches (p++q) r) :
    ∃ a b, r=a++b ∧ List.Forall₂ EdgeMatches p a ∧ List.Forall₂ EdgeMatches q b := by
  induction p generalizing r with
  | nil => exact ⟨[],r,rfl,.nil,h⟩
  | cons p ps ih =>
    cases h with
    | cons h₁ h₂ =>
      obtain ⟨a,b,rfl,ha,hb⟩ := ih _ h₂
      exact ⟨_::a,b,rfl,.cons h₁ ha,hb⟩

theorem node_matches (a out : List Pair) (f : List Curve) (e : Edges) (r : List RealEdge)
    (seed : Pair) (g : Curve) (hm : ListMatches a f) (he : List.Forall₂ EdgeMatches (edgeList e) r)
    (hs : CurveMatches seed g) (hp : nodePolicy a e seed (some out)) : ListMatches out (foldEdges f g r) := by
  obtain ⟨p,hp',h⟩ := hp
  cases p with
  | none => contradiction
  | some u =>
    obtain ⟨q,hq,h⟩ := h
    cases q with
    | none => contradiction
    | some v =>
      cases he with
      | cons hfirst hrest =>
        obtain ⟨l,r,heq,hl,hr⟩ := split_edges _ _ _ hrest
        subst heq
        have hu := accumulation_matches _ _ _ _ _ _ _ hm hfirst hs hp'
        have hv := optional_matches _ _ _ _ _ _ _ hu hl hs hq
        have hw := optional_matches _ _ _ _ _ _ _ hv hr hs h
        simpa [foldEdges,List.foldl_append] using hw

theorem edge_tape_length (p : List Edges) (r : List (List RealEdge)) (h : EdgeTapeMatches p r) : p.length=r.length :=
  h.length_eq

theorem edge_tape_get (p : List Edges) (r : List (List RealEdge)) (h : EdgeTapeMatches p r) (i : Nat) (hi : i<p.length) :
    List.Forall₂ EdgeMatches (edgeList p[i]!) r[i]! := by
  have hr : i<r.length := by rw [←h.length_eq]; exact hi
  rw [getElem!_pos p i hi,getElem!_pos r i hr]
  exact h.get hi hr

theorem reverse_prefix_matches (inputs : Nat) (p : List Edges) (r : List (List RealEdge)) (n : Nat)
    (a : List Pair) (h : EdgeTapeMatches p r) (hp : reversePrefix inputs p (initial (inputs+p.length)) n (some a))
    (hn : n≤p.length) : ListMatches a (sweep r inputs n) := by
  induction n generalizing a with
  | zero =>
    have he : a=initial (inputs+p.length) := Option.some.inj hp
    subst a
    change ListMatches (initial (inputs+p.length)) ((List.replicate (inputs+r.length) (fun _ : ℝ => (0:ℝ))).set (inputs+r.length-1) (fun _ => 1))
    rw [←h.length_eq]
    exact initial_matches _
  | succ n ih =>
    obtain ⟨o,ho,hstep⟩ := hp
    cases o with
    | none => contradiction
    | some old =>
      have hm := ih old ho (by omega)
      let k := p.length-(n+1)
      have hk : k<p.length := by dsimp [k]; omega
      have hb : inputs+k<old.length := by rw [hm.1,sweep_length,←h.length_eq]; omega
      have hs := hm.2 _ hb
      have he := edge_tape_get p r h k hk
      have hh := node_matches old a (sweep r inputs n) p[k]! r[k]! old[inputs+k]! (sweep r inputs n)[inputs+k]! hm he hs hstep
      change ListMatches a (foldEdges (sweep r inputs n) (sweep r inputs n)[inputs+(r.length-(n+1))]! r[r.length-(n+1)]!)
      rw [←h.length_eq]
      exact hh

/-- Independent real trace and reverse recurrence, connected to the native
    forward/reverse result without assumptions about accepted operands. -/
noncomputable def realTrace (x : Words) (c : Code) : RealForward :=
  realForward (inputCurves (fun i=>inputCurve x.val[i]!) x.length) c c.length

theorem policy_curves (x : Words) (c : Code) (t a : Tape) (hp : nativePolicy x c (some (t,a))) :
    ListMatches t.val (realTrace x c).1 ∧ ListMatches a.val (sweep (realTrace x c).2 x.length c.length) := by
  unfold nativePolicy adPolicy at hp
  split at hp
  next hv =>
    obtain ⟨o,ho,hp⟩ := hp
    cases o with
    | none => contradiction
    | some tr =>
      obtain ⟨p,hp',hp⟩ := hp
      cases p with
      | none => contradiction
      | some f =>
        obtain ⟨q,hq,hp⟩ := hp
        cases q with
        | none => contradiction
        | some adj =>
          have he : (t.val,a.val)=(f.1,adj) := Option.some.inj hp
          have ht : t.val=f.1 := congrArg Prod.fst he
          have ha : a.val=adj := congrArg Prod.snd he
          have hlen := (forward_lengths tr c _ _ hp').2
          have hm := forward_prefix_matches tr _ c c.length f (input_prefix_matches x x.length tr ho) hp'
          unfold reversePolicy at hq
          split at hq
          next hvalid =>
            rw [ht,ha]
            refine ⟨hm.1,?_⟩
            have hr := reverse_prefix_matches x.length f.2 (realTrace x c).2 f.2.length adj hm.2 (by simpa only [hlen] using hq) (Nat.le_refl _)
            simpa only [hlen] using hr
          next => contradiction
  next => contradiction

end AxiomADResearch.NativeExactSsaExtendedGraphCurves
