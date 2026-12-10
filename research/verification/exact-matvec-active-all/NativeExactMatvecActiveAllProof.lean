import ExactMatvecActiveAll
import NativeExactMatvecDynamicProof
import NativeExactMatvecAllProof

namespace AxiomADResearch.NativeExactMatvecActiveAllProof
open Aeneas Aeneas.Std Result ControlFlow native_guards exact_matvec exact_matvec_active_all
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof NativeExactMatvecPullbackProof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev Pairs := alloc.vec.Vec Pair
abbrev count (a x : Words) (v : Words) : Nat := v.length+x.length+a.length
abbrev valid (len rows cols : Nat) : Prop := rows*cols=len ∧ rows+cols+len ≤ 1048576

def countPost (len rows cols : Usize) (o : Option Usize) : Prop :=
  match o with
  | none => ¬ valid len.val rows.val cols.val
  | some n => valid len.val rows.val cols.val ∧ n.val=rows.val+cols.val+len.val

theorem output_count_spec (len rows cols : Usize) :
    output_count len rows cols ⦃ r => countPost len rows cols r ⦄ := by
  unfold output_count
  split
  next h =>
    have hb : 1048576 < len.val := by scalar_tac
    exact (WP.spec_ok _).mpr (by unfold countPost valid; omega)
  next h =>
    have hl : len.val ≤ 1048576 := by scalar_tac
    split
    next h =>
      have hb : 1048576 < rows.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by unfold countPost valid; omega)
    next h =>
      have hr : rows.val ≤ 1048576 := by scalar_tac
      split
      next h =>
        have hb : 1048576 < cols.val := by scalar_tac
        exact (WP.spec_ok _).mpr (by unfold countPost valid; omega)
      next h =>
        have hc : cols.val ≤ 1048576 := by scalar_tac
        have hs := Usize.checked_mul_bv_spec rows cols
        have hm : len.val ≤ Usize.max := by scalar_tac
        cases he : Usize.checked_mul rows cols with
        | none =>
          rw [he] at hs
          have hn : rows.val*cols.val ≠ len.val := by omega
          simp [he,Aeneas.Std.lift,WP.spec_ok,countPost,valid,hn]
        | some n =>
          rw [he] at hs
          simp only [he,Aeneas.Std.lift]
          apply WP.spec_bind (Pₘ := fun o => o=some n) ((WP.spec_ok _).mpr rfl)
          intro o ho
          subst o
          dsimp only
          split
          next h =>
            subst n
            have heq : rows.val*cols.val=len.val := hs.2.1.symm
            have hmax : 3145728 ≤ Usize.max := by
              rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
            apply WP.spec_bind (Usize.add_spec (x:=rows) (y:=cols) (by omega))
            intro s hsum
            have hsum' : s.val=rows.val+cols.val := hsum
            apply WP.spec_bind (Usize.add_spec (x:=s) (y:=len) (by omega))
            intro k hk
            have hk' : k.val=rows.val+cols.val+len.val := by rw [hk,hsum']
            split
            next h =>
              have hb : 1048576 < k.val := h
              exact (WP.spec_ok _).mpr (by unfold countPost valid; omega)
            next h =>
              have hb : k.val ≤ 1048576 := Nat.le_of_not_gt h
              exact (WP.spec_ok _).mpr ⟨⟨heq,by omega⟩,hk'⟩
          next h =>
            have hn : rows.val*cols.val ≠ len.val := by
              intro heq; apply h; exact UScalar.eq_of_val_eq (hs.2.1.trans heq)
            simp [WP.spec_ok,countPost,valid,hn]

/-- Independent coordinate ordering over naturals, without machine index operations. -/
def coordPolicy (a x : Words) (v : Words) (i : Nat) (r : Option Pair) : Prop :=
  if i<v.length then rowPrefix a x (i*x.length) x.length r
  else if i-v.length<x.length then NativeExactMatvecDynamicProof.columnPrefix a v x.length (i-v.length) v.length r
  else if x.length=0 ∨ i-v.length-x.length≥a.length then r=none
  else pairPolicy (NativeExactMatvecDynamicProof.matrixLane x v ((i-v.length-x.length)/x.length) ((i-v.length-x.length)%x.length)) r

theorem coord_functional (a x : Words) (v : Words) (i : Nat) : Functional (coordPolicy a x v i) := by
  unfold coordPolicy
  split
  · exact prefix_unique _ _ _ _
  · split
    · exact NativeExactMatvecDynamicProof.column_prefix_unique _ _ _ _ _
    · split
      · intro r s hr hs; exact hr.trans hs.symm
      · apply rbind_functional (mul_jet_functional _ _ _ _)
        intro p; exact return_functional _

theorem coord_spec (a x : Words) (v : Words) (i : Usize) (he : v.length*x.length=a.length) :
    coordinate a x v i ⦃ r => coordPolicy a x v i.val r ⦄ := by
  unfold coordinate
  dsimp only
  split
  next h =>
    have hi : i.val<v.length := h
    apply WP.spec_mono (row_policy a x (Slice.len v) i)
    intro r hr
    have hs : shape a.length v.length x.length i.val := ⟨hi,he⟩
    simpa only [rowPolicy,Slice.len_val,ite_eq_left hs,coordPolicy,ite_eq_left hi] using hr
  next h =>
    have hi : v.length ≤ i.val := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x:=i) (y:=Slice.len v) hi)
    intro j hj
    have hj' : j.val=i.val-v.length := by scalar_tac
    split
    next h =>
      have hgood : j.val<x.length := h
      have hs : columnShape a.length v.length x.length j.val := ⟨hgood,he⟩
      apply WP.spec_mono (NativeExactMatvecDynamicProof.column_policy a v (Slice.len x) j)
      intro r hr
      simpa only [NativeExactMatvecDynamicProof.columnPolicy,Slice.len_val,ite_eq_left hs,coordPolicy,not_lt.mpr hi,ite_false,← hj',ite_eq_left hgood] using hr
    next h =>
      have hjb : x.length ≤ j.val := by scalar_tac
      apply WP.spec_bind (Usize.sub_spec (x:=j) (y:=Slice.len x) hjb)
      intro k hk
      have hk' : k.val=i.val-v.length-x.length := by scalar_tac
      have hk'' : k.val=j.val-x.length := hk.1
      apply WP.spec_bind (core.slice.Slice.is_empty_spec x)
      intro b hb
      cases b with
      | true =>
        simp only [ite_true]

        have hz : x.length=0 := by simpa using hb.symm
        simp only [WP.spec_ok,coordPolicy,not_lt.mpr hi,ite_false,← hj',not_lt.mpr hjb,hz,true_or,ite_true,Nat.not_lt_zero,ite_false]
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        have hz : x.length≠0 := by simpa using hb.symm
        split
        next h =>
          have hbad : a.length ≤ k.val := by scalar_tac
          simp only [WP.spec_ok,coordPolicy,not_lt.mpr hi,ite_false,← hj',not_lt.mpr hjb,← hk'',hbad,or_true,ite_true]
        next h =>
          have hkbound : k.val<a.length := by scalar_tac
          apply WP.spec_bind (Usize.div_spec k (y:=Slice.len x) hz)
          intro row hrow
          have hrow' : row.val=k.val/x.length := hrow
          apply WP.spec_bind (Usize.rem_spec k (y:=Slice.len x) hz)
          intro col hcol
          have hcol' : col.val=k.val%x.length := hcol
          have hr : row.val<v.length := by
            rw [hrow',Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hz)]
            rw [he]; exact hkbound
          have hc : col.val<x.length := by rw [hcol']; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hz)
          have hs : matrixShape a.length v.length x.length row.val col.val := ⟨hr,hc,he⟩
          apply WP.spec_mono (NativeExactMatvecDynamicProof.matrix_policy (Slice.len a) x v row col)
          intro r hpol
          simp only [NativeExactMatvecDynamicProof.matrixPolicy,Slice.len_val,ite_eq_left hs] at hpol
          simpa only [coordPolicy,not_lt.mpr hi,ite_false,← hj',not_lt.mpr hjb,← hk'',hz,not_le.mpr hkbound,false_or,← hrow',← hcol'] using hpol

/-- An atomic array either contains all admitted coordinates, or rejects if
    at least one coordinate rejects. The shape and cap are independent. -/
def arrayPolicy (a x : Words) (v : Words) (r : Option Pairs) : Prop :=
  if valid a.length v.length x.length then
    match r with
    | none => ∃ k<count a x v, coordPolicy a x v k none
    | some out => out.length=count a x v ∧ ∀ k<count a x v, coordPolicy a x v k (some out.val[k]!)
  else r=none

theorem array_functional (a x : Words) (v : Words) : Functional (arrayPolicy a x v) := by
  intro r s hr hs
  unfold arrayPolicy at hr hs
  split at hr
  next hv =>
    simp only [ite_eq_left hv] at hs
    cases r with
    | none =>
      cases s with
      | none => rfl
      | some o =>
        obtain ⟨k,hk,hbad⟩ := hr
        have hh := coord_functional a x v k none (some o.val[k]!) hbad (hs.2 k hk)
        contradiction
    | some p =>
      cases s with
      | none =>
        obtain ⟨k,hk,hbad⟩ := hs
        have hh := coord_functional a x v k none (some p.val[k]!) hbad (hr.2 k hk)
        contradiction
      | some q =>
        apply congrArg some
        apply alloc.vec.Vec.ext
        apply List.ext_getElem (by exact hr.1.trans hs.1.symm)
        intro k hk hk'
        have hh := Option.some.inj (coord_functional a x v k _ _ (hr.2 k (by rw [← hr.1]; exact hk)) (hs.2 k (by rw [← hs.1]; exact hk')))
        simpa only [getElem!_pos p.val k hk,getElem!_pos q.val k hk'] using hh
  next hv =>
    simp only [ite_eq_right hv] at hs
    exact hr.trans hs.symm

theorem array_loop_spec (a x : Words) (v : Words) (n : Usize)
    (hv : valid a.length v.length x.length) (hn : n.val=count a x v) :
    exact_matvec_active_all_loop a x v n (alloc.vec.Vec.new Pair) 0#usize ⦃ r => arrayPolicy a x v r ⦄ := by
  unfold exact_matvec_active_all_loop
  apply loop.spec_decr_nat (fun p : Pairs × Usize => n.val-p.2.val)
    (fun p => p.2.val≤n.val ∧ p.1.length=p.2.val ∧
      ∀ k<p.2.val, coordPolicy a x v k (some p.1.val[k]!)) _ _ _ ?_ ?_
  · rintro ⟨out,i⟩ ⟨hi,hlen,hp⟩
    dsimp only at hi hlen hp ⊢
    change out.val.length=i.val at hlen
    unfold exact_matvec_active_all_loop.body
    split
    next h =>
      have hib : i.val<n.val := h
      apply WP.spec_bind (coord_spec a x v i hv.1)
      intro r hr
      cases r with
      | none =>
        apply (WP.spec_ok _).mpr
        simp only [arrayPolicy,ite_eq_left hv]
        exact ⟨i.val,by omega,hr⟩
      | some z =>
        apply WP.spec_bind (alloc.vec.Vec.push_spec out z (by scalar_tac))
        intro out' hout
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
        intro j hj
        have hj' : j.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · change out'.val.length=j.val
          rw [hout,List.length_append,List.length_singleton,hlen,hj']
        · intro k hk
          rw [hout]
          by_cases hki : k < i.val
          · have hh : k<out.val.length := by omega
            rw [List.getElem!_append_left _ _ _ hh]
            exact hp k hki
          · have hke : k=i.val := by omega
            subst k
            have he : i.val=out.val.length := hlen.symm
            rw [List.getElem!_append_right _ _ _ (by omega)]
            have hz : i.val-out.val.length=0 := by omega
            simpa only [hz,List.getElem!_cons_zero] using hr
    next h =>
      have hlast : i.val=n.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      simp only [arrayPolicy,ite_eq_left hv]
      refine ⟨?_,fun k hk => hp k (by omega)⟩
      change out.val.length=count a x v
      omega
  · simp

theorem array_policy (a x : Words) (v : Words) :
    exact_matvec_active_all a x v ⦃ r => arrayPolicy a x v r ⦄ := by
  unfold exact_matvec_active_all
  dsimp only
  apply WP.spec_bind (output_count_spec (Slice.len a) (Slice.len v) (Slice.len x))
  intro o ho
  cases o with
  | none =>
    have hn : ¬ valid a.length v.length x.length := ho
    simp [WP.spec_ok,arrayPolicy,hn]
  | some n => exact array_loop_spec a x v n ho.1 ho.2

/-- Decoded expected value/direction from the independent coordinate models. -/
noncomputable def coordValue (a x : Words) (v : Words) (i : Nat) : ℚ × ℚ :=
  if i<v.length then (prefixV a x (i*x.length) x.length,prefixT a x (i*x.length) x.length)
  else if i-v.length<x.length then (NativeExactMatvecDynamicProof.columnV a v x.length (i-v.length) v.length,NativeExactMatvecDynamicProof.columnT a v x.length (i-v.length) v.length)
  else let l := NativeExactMatvecDynamicProof.matrixLane x v ((i-v.length-x.length)/x.length) ((i-v.length-x.length)%x.length)
       (laneValue l,laneTangent l)

theorem coord_value (a x : Words) (v : Words) (i : Nat) (p : Pair)
    (h : coordPolicy a x v i (some p)) :
    wordDecode p.1=some (coordValue a x v i).1 ∧ wordDecode p.2=some (coordValue a x v i).2 := by
  unfold coordPolicy at h
  unfold coordValue
  split at h
  next hi =>
    simp only [ite_eq_left hi]
    exact (prefix_value _ _ _ _ _ h).2
  next hi =>
    simp only [ite_eq_right hi]
    split at h
    next hj =>
      simp only [ite_eq_left hj]
      exact (NativeExactMatvecDynamicProof.column_prefix_value _ _ _ _ _ _ h).2
    next hj =>
      simp only [ite_eq_right hj]
      split at h
      · contradiction
      · exact (matrix_pair_value _ _ h).2

/-- The returned array also carries the classical derivative contracts for
    every actual forward and reverse coordinate, not just numerical agreement. -/
def arrayCoordinatePost (a x : Words) (v : Words) (out : Pairs) : Prop :=
  (∀ row : Usize, row.val < v.length → rowPost a x (Slice.len v) row (some out.val[row.val]!)) ∧
  (∀ col : Usize, col.val < x.length → NativeExactMatvecDynamicProof.columnPost a v (Slice.len x) col
    (some out.val[v.length+col.val]!)) ∧
  (∀ row col : Usize, row.val < v.length → col.val < x.length →
    NativeExactMatvecDynamicProof.matrixPost (Slice.len a) x v row col
      (some out.val[v.length+x.length+(row.val*x.length+col.val)]!))

theorem array_coordinate_post (a x : Words) (v : Words) (out : Pairs)
    (hv : valid a.length v.length x.length)
    (hp : ∀ k<count a x v, coordPolicy a x v k (some out.val[k]!)) : arrayCoordinatePost a x v out := by
  refine ⟨?_,?_,?_⟩
  · intro row hr
    apply row_policy_value
    have hs : shape a.length v.length x.length row.val := ⟨hr,hv.1⟩
    have hb : row.val<count a x v := by unfold count; omega
    have h := hp row.val hb
    simpa only [rowPolicy,Slice.len_val,ite_eq_left hs,coordPolicy,ite_eq_left hr] using h
  · intro col hc
    apply NativeExactMatvecDynamicProof.column_policy_value
    have hs : columnShape a.length v.length x.length col.val := ⟨hc,hv.1⟩
    have hb : v.length+col.val<count a x v := by unfold count; omega
    have h := hp (v.length+col.val) hb
    have hn : ¬ v.length+col.val<v.length := by omega
    simpa only [NativeExactMatvecDynamicProof.columnPolicy,Slice.len_val,ite_eq_left hs,coordPolicy,ite_eq_right hn,Nat.add_sub_cancel_left,ite_eq_left hc] using h
  · intro row col hr hc
    apply NativeExactMatvecDynamicProof.matrix_policy_value
    have hs : matrixShape a.length v.length x.length row.val col.val := ⟨hr,hc,hv.1⟩
    let k := row.val*x.length+col.val
    let i := v.length+x.length+k
    have hk : k<a.length := column_index a.length v.length x.length col.val row.val ⟨hc,hv.1⟩ hr
    have hb : i<count a x v := by unfold i count; omega
    have hi : ¬ i<v.length := by unfold i; omega
    have hsub : i-v.length=x.length+k := by unfold i; omega
    have hi' : ¬ x.length+k<x.length := by omega
    have hsub' : x.length+k-x.length=k := by omega
    have hz : x.length≠0 := by omega
    have hdiv : k/x.length=row.val := by
      unfold k
      rw [Nat.mul_comm row.val x.length,Nat.mul_add_div (Nat.pos_of_ne_zero hz),Nat.div_eq_of_lt hc,Nat.add_zero]
    have hmod : k%x.length=col.val := by
      unfold k
      rw [Nat.mul_comm row.val x.length,Nat.mul_add_mod,Nat.mod_eq_of_lt hc]
    have h := hp i hb
    have hbad : ¬ (x.length=0 ∨ k≥a.length) := by omega
    simpa only [NativeExactMatvecDynamicProof.matrixPolicy,Slice.len_val,ite_eq_left hs,coordPolicy,ite_eq_right hi,hsub,ite_eq_right hi',hsub',ite_eq_right hbad,hdiv,hmod,i,k] using h

def arrayPost (a x : Words) (v : Words) (o : Option Pairs) : Prop :=
  ∀ out, o=some out → valid a.length v.length x.length ∧ out.length=count a x v ∧
    (∀ k<count a x v,
      wordDecode out.val[k]!.1=some (coordValue a x v k).1 ∧
      wordDecode out.val[k]!.2=some (coordValue a x v k).2) ∧ arrayCoordinatePost a x v out

theorem array_policy_value (a x : Words) (v : Words) (o : Option Pairs)
    (hp : arrayPolicy a x v o) : arrayPost a x v o := by
  intro out ho
  subst o
  unfold arrayPolicy at hp
  split at hp
  next hv => exact ⟨hv,hp.1,(fun k hk => coord_value a x v k _ (hp.2 k hk)),array_coordinate_post a x v out hv hp.2⟩
  next => contradiction

theorem array_complete (a x : Words) (v : Words) :
    CompletePolicyRefinement (exact_matvec_active_all a x v) (arrayPolicy a x v) (arrayPost a x v) := by
  apply complete_policy_refinement _ (array_functional a x v)
  apply WP.spec_mono (array_policy a x v)
  intro r hr
  exact ⟨hr,array_policy_value a x v r hr⟩

end AxiomADResearch.NativeExactMatvecActiveAllProof
