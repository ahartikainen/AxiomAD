import ExactMatvecSsaExtended
import NativeExactSsaForwardProof
import NativeExactMatvecActiveAllProof

namespace AxiomADResearch.NativeExactMatvecSsaExtendedIOProof
open Aeneas Aeneas.Std Result ControlFlow native_guards exact_matvec exact_matvec_ssa_extended
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof NativeExactSsaForwardProof
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev Leaves := alloc.vec.Vec ActiveWord

def asWord (p : Pair) : ActiveWord := ⟨p.1,p.2⟩
def asPair (w : ActiveWord) : Pair := (w.value,w.direction)

theorem word_roundtrip (w : ActiveWord) : asWord (asPair w)=w := by cases w; rfl

def natRowPolicy (a x : Words) (rows k : Nat) (r : Option Pair) : Prop :=
  if shape a.length rows x.length k then rowPrefix a x (k*x.length) x.length r else r=none

theorem nat_row_functional (a x : Words) (rows k : Nat) : Functional (natRowPolicy a x rows k) := by
  unfold natRowPolicy
  split
  · exact prefix_unique _ _ _ _
  · intro r s hr hs; exact hr.trans hs.symm

theorem nat_row_spec (a x : Words) (rows i : Usize) :
    exact_matvec_row a x rows i ⦃ r => natRowPolicy a x rows.val i.val r ⦄ := by
  exact row_policy a x rows i

def leavesPolicy (a x : Words) (rows : Nat) (r : Option Leaves) : Prop :=
  match r with
  | none => ∃ k<rows, natRowPolicy a x rows k none
  | some out => out.length=rows ∧ ∀ k<rows, natRowPolicy a x rows k (some (asPair out.val[k]!))

theorem leaves_functional (a x : Words) (rows : Nat) : Functional (leavesPolicy a x rows) := by
  intro r s hr hs
  cases r with
  | none =>
    cases s with
    | none => rfl
    | some out =>
      obtain ⟨k,hk,hbad⟩ := hr
      have hh := nat_row_functional a x rows k _ _ hbad (hs.2 k hk)
      contradiction
  | some p =>
    cases s with
    | none =>
      obtain ⟨k,hk,hbad⟩ := hs
      have hh := nat_row_functional a x rows k _ _ hbad (hr.2 k hk)
      contradiction
    | some q =>
      apply congrArg some
      apply alloc.vec.Vec.ext
      apply List.ext_getElem (by exact hr.1.trans hs.1.symm)
      intro k hk hk'
      have hh := Option.some.inj (nat_row_functional a x rows k _ _ (hr.2 k (by rw [←hr.1]; exact hk)) (hs.2 k (by rw [←hs.1]; exact hk')))
      have he := congrArg asWord hh
      simp only [word_roundtrip] at he
      simpa only [getElem!_pos p.val k hk,getElem!_pos q.val k hk'] using he

theorem leaves_spec (a x : Words) (rows : Usize) :
    row_leaves a x rows ⦃ r => leavesPolicy a x rows.val r ⦄ := by
  unfold row_leaves row_leaves_loop
  apply loop.spec_decr_nat (fun p : Leaves×Usize => rows.val-p.2.val)
    (fun p => p.2.val≤rows.val ∧ p.1.length=p.2.val ∧ ∀ k<p.2.val,
       natRowPolicy a x rows.val k (some (asPair p.1.val[k]!))) _ _ _ ?_ ?_
  · rintro ⟨out,i⟩ ⟨hi,hlen,hp⟩
    dsimp only at hi hlen hp ⊢
    change out.val.length=i.val at hlen
    unfold row_leaves_loop.body
    split
    next h =>
      have hib : i.val < rows.val := h
      apply WP.spec_bind (nat_row_spec a x rows i)
      intro r hr
      cases r with
      | none => exact (WP.spec_ok _).mpr ⟨i.val,hib,hr⟩
      | some z =>
        apply WP.spec_bind (alloc.vec.Vec.push_spec out (asWord z) (by scalar_tac))
        intro out' hout
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
        intro j hj
        have hj' : j.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        refine ⟨⟨show j.val≤rows.val from by omega,?_,?_⟩,show rows.val-j.val<rows.val-i.val from by omega⟩
        · change out'.val.length=j.val
          rw [hout,List.length_append,List.length_singleton,hlen,hj']
        · intro k hk
          change k < j.val at hk
          change natRowPolicy a x rows.val k (some (asPair out'.val[k]!))
          rw [hout]
          by_cases hki : k < i.val
          · rw [List.getElem!_append_left _ _ _ (by omega)]
            exact hp k hki
          · have he : k=i.val := by omega
            subst k
            rw [List.getElem!_append_right _ _ _ (by omega)]
            have hz : i.val-out.val.length=0 := by omega
            simpa only [hz,List.getElem!_cons_zero,asPair,asWord] using hr
    next h =>
      have he : i.val=rows.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      exact ⟨show out.val.length=rows.val from by omega,fun k hk => hp k (by omega)⟩
  · simp

/-- The wrapper extracts the first `rows` reverse pairs without changing bits. -/
theorem seed_spec (adj : Slice Pair) (rows : Usize) (hb : rows.val≤adj.length) :
    seed_leaves adj rows ⦃ r => r.val=(adj.val.take rows.val).map asWord ⦄ := by
  unfold seed_leaves seed_leaves_loop
  apply loop.spec_decr_nat (fun p : Leaves×Usize => rows.val-p.2.val)
    (fun p => p.2.val≤rows.val ∧ p.1.val=(adj.val.take p.2.val).map asWord) _ _ _ ?_ ?_
  · rintro ⟨out,i⟩ ⟨hi,hp⟩
    dsimp only at hi hp ⊢
    have hl : out.length=i.val := by change out.val.length=i.val; simp [hp,Nat.min_eq_left (show i.val≤adj.val.length from by change i.val≤adj.length; omega)]
    unfold seed_leaves_loop.body
    split
    next h =>
      have hib : i.val < rows.val := h
      have hidx : i.val < adj.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec adj i hidx)
      intro p hp'
      apply WP.spec_bind (alloc.vec.Vec.push_spec out (asWord p) (by scalar_tac))
      intro out' hout
      apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
      intro j hj
      have hj' : j.val=i.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      refine ⟨⟨show j.val≤rows.val from by omega,?_⟩,show rows.val-j.val<rows.val-i.val from by omega⟩
      change out'.val=(adj.val.take j.val).map asWord
      rw [hout,hp,hj',List.take_add_one, List.map_append]
      simp [hp',List.getElem?_eq_getElem hidx]
    next h =>
      have he : i.val=rows.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [he] using hp)
  · simp

/-- Export the objective pair followed by the derivative suffix, without
    copying matrix-row outputs into the returned coordinate order. -/
theorem export_spec (trace all : Slice Pair) (rows : Usize) (ht : 0<trace.length)
    (hr : rows.val≤all.length) (hmax : all.length-rows.val+1≤Usize.max) :
    exact_matvec_ssa_extended.export trace all rows ⦃ r => r.val=trace.val[trace.length-1]! :: all.val.drop rows.val ⦄ := by
  unfold exact_matvec_ssa_extended.export
  dsimp only
  apply WP.spec_bind (Usize.sub_spec (x:=Slice.len trace) (y:=1#usize) (by scalar_tac))
  intro j hj
  have hj' : j.val=trace.length-1 := hj.1
  have hidx : j.val < trace.length := by omega
  apply WP.spec_bind (Slice.index_usize_spec trace j hidx)
  intro p hp
  apply WP.spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Pair) p (by simp; scalar_tac))
  intro out hout
  have hp' : p=trace.val[trace.length-1]! := by rw [←hj',getElem!_pos trace.val j.val (show j.val < trace.val.length from hidx)]; exact hp
  rw [←hp']
  unfold export_loop
  apply loop.spec_decr_nat (fun q : Tape×Usize => all.length-q.2.val)
    (fun q => rows.val≤q.2.val ∧ q.2.val≤all.length ∧ q.1.val=p :: (all.val.drop rows.val).take (q.2.val-rows.val)) _ _ _ ?_ ?_
  · rintro ⟨acc,k⟩ ⟨hlo,hhi,hacc⟩
    dsimp only at hlo hhi hacc ⊢
    have hlen : acc.length=1+k.val-rows.val := by
      change acc.val.length=1+k.val-rows.val
      rw [hacc,List.length_cons,List.length_take,List.length_drop,Nat.min_eq_left (by change k.val-rows.val≤all.length-rows.val; omega)]
      omega
    unfold export_loop.body
    dsimp only
    split
    next h =>
      have hk : k.val < all.length := h
      apply WP.spec_bind (Slice.index_usize_spec all k hk)
      intro z hz
      apply WP.spec_bind (alloc.vec.Vec.push_spec acc z (by scalar_tac))
      intro acc' ha'
      apply WP.spec_bind (Usize.add_spec (x:=k) (y:=1#usize) (by scalar_tac))
      intro k' hk'
      have hstep : k'.val=k.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      refine ⟨⟨show rows.val≤k'.val from by omega,show k'.val≤all.length from by omega,?_⟩,show all.length-k'.val<all.length-k.val from by omega⟩
      change acc'.val=p :: (all.val.drop rows.val).take (k'.val-rows.val)
      have hsub : k'.val-rows.val=k.val-rows.val+1 := by omega
      rw [ha',hacc,hsub,List.take_add_one]
      simp only [List.cons_append, List.cons.injEq, true_and]
      have hi : k.val-rows.val<(all.val.drop rows.val).length := by rw [List.length_drop]; change k.val-rows.val < all.length-rows.val; omega
      rw [List.getElem?_eq_getElem hi]
      simp only [Option.toList_some,List.getElem_drop]
      have he : rows.val+(k.val-rows.val)=k.val := by omega
      congr 1
      simpa [he] using hz
    next h =>
      have he : k.val=all.length := by scalar_tac
      apply (WP.spec_ok _).mpr
      change acc.val=p :: all.val.drop rows.val
      rw [hacc,he,List.take_of_length_le (by simp)]
  · refine ⟨show rows.val≤rows.val from le_rfl,hr,?_⟩
    change out.val=p :: (all.val.drop rows.val).take (rows.val-rows.val)
    simpa using hout

end AxiomADResearch.NativeExactMatvecSsaExtendedIOProof
