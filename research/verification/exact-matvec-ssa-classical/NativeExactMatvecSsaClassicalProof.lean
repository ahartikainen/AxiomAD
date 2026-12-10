import NativeExactMatvecSsaCalculus
import NativeExactMatvecSsaWrapperProof

namespace AxiomADResearch.NativeExactMatvecSsaClassicalProof
open Aeneas Aeneas.Std Result native_guards exact_ssa exact_matvec exact_matvec_ssa
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof NativeExactSsaForwardProof NativeExactSsaReverseProof
open NativeExactSsaSeedProof NativeExactSsaClassicalProof NativeExactMatvecSsaIOProof
open NativeExactMatvecSsaWrapperProof NativeExactMatvecSsaCalculus NativeExactMatvecGraphProof NativeExactSsaTransposeCalculus
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

noncomputable def matCurve (a x : Words) (s : ℝ) (i : Nat) (j : Fin x.length) : ℝ :=
  inputCurve a.val[i*x.length+j.val]! s
noncomputable def vecCurve (x : Words) (s : ℝ) (j : Fin x.length) : ℝ := inputCurve x.val[j.val]! s

theorem input_curve_deriv (w : ActiveWord) : HasDerivAt (inputCurve w) (qword w.direction : ℝ) 0 := by
  exact NativeExactMatvecDynamicCalculus.line_derivative (qword w.value : ℝ) (qword w.direction : ℝ) 0

theorem row_matches (a x : Words) (rows k : Nat) (p : Pair)
    (hp : natRowPolicy a x rows k (some p)) : CurveMatches p (rowsAlong (matCurve a x) (vecCurve x) k) := by
  unfold natRowPolicy at hp
  split at hp
  next hs =>
    obtain ⟨_,hv,ht⟩ := prefix_value a x _ _ p hp
    refine ⟨_,_,hv,ht,?_,?_⟩
    · simp [rowsAlong,matCurve,vecCurve,inputCurve,prefixV,laneValue,laneAt,lane,qword,Rat.cast_sum]
    · have h (j : Fin x.length) := (input_curve_deriv a.val[k*x.length+j.val]!).fun_mul (input_curve_deriv x.val[j.val]!)
      have hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => h j)
      change HasDerivAt (fun s : ℝ => ∑ j : Fin x.length, inputCurve a.val[k*x.length+j.val]! s * inputCurve x.val[j.val]! s) _ 0
      simpa [inputCurve,prefixT,laneTangent,laneAt,lane,qword,Rat.cast_sum] using hsum
  next => contradiction

/-- The same forward policy works for nonlinear input paths with the admitted
    value and first derivative at zero. In particular it need not linearize
    the matrix rows as functions when proving classical derivatives. -/
theorem prefix_along_matches (x : Words) (c : Code) (f : Nat → ℝ → ℝ)
    (hf : ∀ i < x.length, CurveMatches (asPair x.val[i]!) (f i))
    (i : Nat) (t : List Pair) (hp : forwardPrefix x c i (some t)) :
    ∀ k < i, CurveMatches t[k]! (along x.length c f i)[k]! := by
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
        intro k hk
        by_cases hb : k < i
        · rw [List.getElem!_append_left _ _ _ (by omega),along_old _ _ _ _ _ hb]
          exact ih u ho k hb
        · have he : k=i := by omega
          subst k
          rw [List.getElem!_append_right _ _ _ (by omega),along_last]
          simp only [hl,Nat.sub_self,List.getElem!_cons_zero]
          unfold nextPolicy at hp'
          split at hp'
          next h =>
            simp only [ite_eq_left h]
            have hz := binary_matches 0#u8 _ _ z (f i) (fun _ => 0) (hf i h) zero_curve hp'
            simpa [realNode] using hz
          next h =>
            simp only [ite_eq_right h]
            dsimp only at hp' ⊢
            split at hp'
            next hb => exact binary_matches _ _ _ _ _ _ (ih u ho _ hb.1) (ih u ho _ hb.2) hp'
            next => contradiction

theorem ad_along_matches (x : Words) (c : Code) (f : Nat → ℝ → ℝ)
    (hf : ∀ i < x.length, CurveMatches (asPair x.val[i]!) (f i)) (t adj : Tape)
    (hp : adPolicy x c (some (t,adj))) :
    valid x c ∧ Chronological c x.length (size x c) ∧
    ListMatches t.val (along x.length c f (size x c)) ∧
    ListMatches adj.val (reverseCurves (along x.length c f (size x c)) c x.length c.length) := by
  obtain ⟨ft,hft,hr⟩ := hp
  cases ft with
  | none => contradiction
  | some ft =>
    obtain ⟨ra,hra,hr⟩ := hr
    cases ra with
    | none => contradiction
    | some ra =>
      have eq : (t,adj)=(ft,ra) := Option.some.inj hr
      obtain ⟨he1,he2⟩ := Prod.mk.inj eq
      subst t; subst adj
      unfold forwardPolicy at hft
      split at hft
      next hv =>
        have hl := prefix_length x c _ _ hft
        have hc := prefix_chronological x c _ _ hft
        have hm : ListMatches ft.val (along x.length c f (size x c)) := by
          refine ⟨by rw [along_length]; exact hl,?_⟩
          intro i hi
          exact prefix_along_matches x c f hf _ _ hft i (by rwa [←hl])
        have hd : (alloc.vec.Vec.deref ft).val=ft.val := by simp [alloc.vec.Vec.deref,Slice.from_val]
        unfold reversePolicy at hra
        split at hra
        next =>
          rw [hd] at hra
          have hs : c.length≤ft.val.length := by change ft.val.length=x.length+c.length at hl; omega
          exact ⟨hv,hc,hm,reverse_prefix_matches _ _ _ _ _ hm hs _ hra⟩
        next => contradiction
      next => contradiction

/-- Extract the real value and derivative of a curve matched by a seed word. -/
theorem word_matches_value (w : ActiveWord) (f : ℝ→ℝ) (h : CurveMatches (asPair w) f) :
    f 0=(qword w.value : ℝ) ∧ HasDerivAt f (qword w.direction : ℝ) 0 := by
  obtain ⟨v,d,hv,hd,hf,hdf⟩ := h
  change wordDecode w.value=some v at hv
  change wordDecode w.direction=some d at hd
  simpa [qword,hv,hd] using And.intro hf hdf

theorem seed_get (v : Leaves) (adj : Tape) (rows i : Nat) (hi : i<rows) (hb : rows≤adj.val.length)
    (hv : v.val=(adj.val.take rows).map asWord) : asPair v.val[i]! = adj.val[i]! := by
  have htake : i<(adj.val.take rows).length := by simp; omega
  have hmap : i<((adj.val.take rows).map asWord).length := by simpa using htake
  rw [hv]
  rw [getElem!_pos ((adj.val.take rows).map asWord) i hmap,List.getElem_map,List.getElem_take,getElem!_pos adj.val i (by omega)]
  rfl

/-- The word-level column output matches the classical partial curve, not a
    fixed or independently supplied cotangent. -/
theorem column_matches (a x v : Words) (rows : Nat) (c : Code) (j : Fin x.length) (p : Pair)
    (hlen : v.length=rows) (hn : 0<rows+c.length) (hc : Chronological c rows (rows+c.length))
    (hseed : ∀ i < rows, CurveMatches (asPair v.val[i]!) (seedAlong rows c (matCurve a x) (vecCurve x) i))
    (hp : NativeExactMatvecDynamicProof.columnPrefix a v x.length j.val v.length (some p)) :
    CurveMatches p (partialX rows c (matCurve a x) (vecCurve x) j) := by
  obtain ⟨_,hv,ht⟩ := NativeExactMatvecDynamicProof.column_prefix_value a v _ _ _ p hp
  have he : partialX rows c (matCurve a x) (vecCurve x) j = fun s =>
      ∑ i : Fin v.length, matCurve a x s i.val j * seedAlong rows c (matCurve a x) (vecCurve x) i.val s := by
    funext s
    rw [partial_x_eq _ _ _ _ _ _ hn hc,←hlen,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [he]
  have hm (i : Fin v.length) := word_matches_value v.val[i.val]! _ (hseed i.val (by rw [←hlen]; exact i.isLt))
  refine ⟨_,_,hv,ht,?_,?_⟩
  · simp only [NativeExactMatvecDynamicProof.columnV,Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hm i).1]
    simp [matCurve,inputCurve,NativeExactMatvecDynamicProof.columnLane,NativeExactMatvecDynamicProof.seedLane,lane,laneValue,qword]
  · have hh (i : Fin v.length) := (input_curve_deriv a.val[i.val*x.length+j.val]!).fun_mul (hm i).2
    have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hh i)
    have eq : (∑ i : Fin v.length, ((qword a.val[i.val*x.length+j.val]!.direction : ℝ) * seedAlong rows c (matCurve a x) (vecCurve x) i.val 0 +
          inputCurve a.val[i.val*x.length+j.val]! 0 * (qword v.val[i.val]!.direction : ℝ))) =
          (NativeExactMatvecDynamicProof.columnT a v x.length j.val v.length : ℝ) := by
      simp only [NativeExactMatvecDynamicProof.columnT,Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hm i).1]
      simp [inputCurve,NativeExactMatvecDynamicProof.columnLane,NativeExactMatvecDynamicProof.seedLane,lane,laneTangent,qword]
    rw [eq] at h
    exact h

theorem matrix_matches (a x v : Words) (rows : Nat) (c : Code) (i : Nat) (j : Fin x.length) (p : Pair)
    (hi : i<rows) (hn : 0<rows+c.length) (hc : Chronological c rows (rows+c.length))
    (hseed : CurveMatches (asPair v.val[i]!) (seedAlong rows c (matCurve a x) (vecCurve x) i))
    (hp : NativeExactMatvecPullbackProof.pairPolicy (NativeExactMatvecDynamicProof.matrixLane x v i j.val) (some p)) :
    CurveMatches p (partialA rows c (matCurve a x) (vecCurve x) i j) := by
  obtain ⟨_,hv,ht⟩ := NativeExactMatvecPullbackProof.matrix_pair_value _ p hp
  have he : partialA rows c (matCurve a x) (vecCurve x) i j = fun s =>
      vecCurve x s j * seedAlong rows c (matCurve a x) (vecCurve x) i s := by
    funext s
    rw [partial_a_eq _ _ _ _ _ _ _ hi hn hc]
    ring
  rw [he]
  obtain ⟨h0,hd⟩ := word_matches_value v.val[i]! _ hseed
  refine ⟨_,_,hv,ht,?_,?_⟩
  · dsimp only
    rw [h0]
    simp [vecCurve,inputCurve,NativeExactMatvecDynamicProof.matrixLane,NativeExactMatvecDynamicProof.seedLane,lane,laneValue,qword]
  · have h := (input_curve_deriv x.val[j.val]!).fun_mul hd
    rw [h0] at h
    simpa [vecCurve,inputCurve,NativeExactMatvecDynamicProof.matrixLane,NativeExactMatvecDynamicProof.seedLane,lane,laneTangent,qword] using h

/-- Complete classical result, with vector coordinates first and row-major
    matrix coordinates second. Directional derivatives of the partial curves
    are the classical Hessian-vector product on the original input line. -/
def classicalPost (a x : Words) (rows : Nat) (c : Code) (r : Option Tape) : Prop :=
  wrapperPost a x rows c r ∧ ∀ out, r=some out →
    CurveMatches out.val[0]! (outputAlong rows c (matCurve a x) (vecCurve x)) ∧
    (∀ j : Fin x.length, CurveMatches out.val[1+j.val]! (partialX rows c (matCurve a x) (vecCurve x) j)) ∧
    (∀ i : Fin rows, ∀ j : Fin x.length, CurveMatches out.val[1+x.length+(i.val*x.length+j.val)]!
      (partialA rows c (matCurve a x) (vecCurve x) i.val j))

theorem exported_get (out arr t : Tape) (rows k : Nat) (hk : rows+k<arr.val.length)
    (h : out.val=t.val[t.length-1]! :: arr.val.drop rows) : out.val[k+1]! = arr.val[rows+k]! := by
  rw [h,List.getElem!_cons_succ,getElem!_pos (arr.val.drop rows) k (by simp; omega),List.getElem_drop,getElem!_pos arr.val (rows+k) hk]

theorem wrapper_classical_value (a x : Words) (rows : Nat) (c : Code) (r : Option Tape)
    (hp : wrapperPolicy a x rows c r) : classicalPost a x rows c r := by
  refine ⟨wrapper_policy_value a x rows c r hp,?_⟩
  intro out he; subst r
  unfold wrapperPolicy at hp
  split at hp
  next hv =>
    obtain ⟨l,hl,h⟩ := hp
    cases l with
    | none => contradiction
    | some leaves =>
      obtain ⟨p,hp,h⟩ := h
      cases p with
      | none => contradiction
      | some p =>
        obtain ⟨t,adj⟩ := p
        obtain ⟨v,hv',h⟩ := h
        obtain ⟨all,hall,h⟩ := h
        cases all with
        | none => contradiction
        | some arr =>
          obtain ⟨z,hz,hout⟩ := h
          have hz' : out=z := Option.some.inj hz
          subst z
          have hleaves : leaves.length=rows := hl.1
          have hd : (alloc.vec.Vec.deref leaves).length=rows := by simpa [alloc.vec.Vec.deref,Slice.from_val] using hleaves
          have hdval : (alloc.vec.Vec.deref leaves).val=leaves.val := by simp [alloc.vec.Vec.deref,Slice.from_val]
          have hrows : ∀ i < (alloc.vec.Vec.deref leaves).length, CurveMatches (asPair (alloc.vec.Vec.deref leaves).val[i]!) (rowsAlong (matCurve a x) (vecCurve x) i) := by
            intro i hi
            rw [hdval]
            exact row_matches a x rows i _ (hl.2 i (by rwa [←hd]))
          have hm := ad_along_matches (alloc.vec.Vec.deref leaves) c _ hrows t adj hp
          simp only [valid,size,hd] at hm
          obtain ⟨⟨hn,_⟩,hc,ht,hadj⟩ := hm
          have htlen : t.val.length=rows+c.length := ht.1.trans (along_length _ _ _ _)
          have hadjlen : adj.val.length=rows+c.length := by rw [hadj.1,reverse_curve_length,along_length]
          have hbound : rows≤adj.val.length := by omega
          have hseedlen : (alloc.vec.Vec.deref v).length=rows := by
            change (alloc.vec.Vec.deref v).val.length=rows
            rw [show (alloc.vec.Vec.deref v).val=v.val by simp [alloc.vec.Vec.deref,Slice.from_val],hv',List.length_map,List.length_take,Nat.min_eq_left hbound]
          have hseeds : ∀ i < rows, CurveMatches (asPair (alloc.vec.Vec.deref v).val[i]!) (seedAlong rows c (matCurve a x) (vecCurve x) i) := by
            intro i hi
            rw [show (alloc.vec.Vec.deref v).val=v.val by simp [alloc.vec.Vec.deref,Slice.from_val],seed_get v adj rows i hi hbound hv']
            exact hadj.2 i (by omega)
          unfold NativeExactMatvecActiveAllProof.arrayPolicy at hall
          split at hall
          next hvalid =>
            obtain ⟨hlen,hcoords⟩ := hall
            have hall' : arr.val.length=rows+x.length+a.length := by simpa only [NativeExactMatvecActiveAllProof.count,hseedlen] using hlen
            refine ⟨?_,?_,?_⟩
            · have hlast : t.val.length-1<t.val.length := by omega
              have hlast' := ht.2 (t.val.length-1) hlast
              simpa only [hout,List.getElem!_cons_zero,htlen,outputAlong] using hlast'
            · intro j
              have hj : j.val<x.length := j.isLt
              have hb : rows+j.val<NativeExactMatvecActiveAllProof.count a x (alloc.vec.Vec.deref v) := by unfold NativeExactMatvecActiveAllProof.count; omega
              have hcoord := hcoords (rows+j.val) hb
              have hn' : ¬ rows+j.val<rows := by omega
              simp only [NativeExactMatvecActiveAllProof.coordPolicy,hseedlen,ite_eq_right hn',Nat.add_sub_cancel_left,ite_eq_left hj] at hcoord
              have h := column_matches a x (alloc.vec.Vec.deref v) rows c j _ hseedlen hn hc hseeds (by simpa only [hseedlen] using hcoord)
              rw [Nat.add_comm 1 j.val,exported_get out arr t rows j.val (by omega) hout]
              exact h
            · intro i j
              let k := i.val*x.length+j.val
              have hk : k<a.length := NativeExactMatvecPullbackProof.column_index a.length rows x.length j.val i.val ⟨j.isLt,hv.1⟩ i.isLt
              have hb : rows+x.length+k<NativeExactMatvecActiveAllProof.count a x (alloc.vec.Vec.deref v) := by unfold NativeExactMatvecActiveAllProof.count; omega
              have hcoord := hcoords (rows+x.length+k) hb
              have hn' : ¬ rows+x.length+k<rows := by omega
              have hsub : rows+x.length+k-rows=x.length+k := by omega
              have hn'' : ¬ x.length+k<x.length := by omega
              have hsub' : x.length+k-x.length=k := by omega
              have hz : x.length≠0 := by have := j.isLt; omega
              have hbad : ¬ (x.length=0 ∨ k≥a.length) := by omega
              have hdiv : k/x.length=i.val := by
                unfold k
                rw [Nat.mul_comm i.val x.length,Nat.mul_add_div (Nat.pos_of_ne_zero hz),Nat.div_eq_of_lt j.isLt,Nat.add_zero]
              have hmod : k%x.length=j.val := by
                unfold k
                rw [Nat.mul_comm i.val x.length,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
              simp only [NativeExactMatvecActiveAllProof.coordPolicy,hseedlen,ite_eq_right hn',hsub,ite_eq_right hn'',hsub',ite_eq_right hbad,hdiv,hmod] at hcoord
              have h := matrix_matches a x (alloc.vec.Vec.deref v) rows c i.val j _ i.isLt hn hc (hseeds i.val i.isLt) hcoord
              have he : 1+x.length+k=(x.length+k)+1 := by omega
              change CurveMatches out.val[1+x.length+k]! _
              rw [he,exported_get out arr t rows (x.length+k) (by omega) hout]
              simpa only [Nat.add_assoc] using h
          next => contradiction
  next => contradiction

theorem classical_complete (a x : Words) (rows : Usize) (c : Code) :
    CompletePolicyRefinement (exact_matvec_ssa_ad a x rows c) (wrapperPolicy a x rows.val c) (classicalPost a x rows.val c) := by
  apply complete_policy_refinement _ (wrapper_functional a x rows.val c)
  exact WP.spec_mono (wrapper_policy a x rows c) (fun r hr => ⟨hr,wrapper_classical_value _ _ _ _ _ hr⟩)

end AxiomADResearch.NativeExactMatvecSsaClassicalProof
