import NativeExactMatvecSsaExtendedIOProof
import NativeExactSsaExtendedAdmission

namespace AxiomADResearch.NativeExactMatvecSsaExtendedWrapperProof
open Aeneas Aeneas.Std Result native_guards exact_matvec exact_matvec_ssa_extended
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof
open NativeExactSsaForwardProof (Tape cap cap_value)
open NativeExactSsaExtendedTraversal (Code)
open NativeExactSsaExtendedAdmission NativeExactMatvecSsaExtendedIOProof
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev wrapperValid (a x : Words) (rows : Nat) (c : Code) : Prop :=
  rows*x.length=a.length ∧ rows+x.length+a.length≤cap ∧ rows+c.length≤cap

def exportPolicy (t all : Tape) (rows : Nat) (r : Option Tape) : Prop :=
  ∃ z, r=some z ∧ z.val=t.val[t.length-1]! :: all.val.drop rows

def seedPolicy (a x : Words) (rows : Nat) (t adj : Tape) (r : Option Tape) : Prop :=
  ∃ v : Leaves, v.val=(adj.val.take rows).map asWord ∧
    RBind (NativeExactMatvecActiveAllProof.arrayPolicy a x (alloc.vec.Vec.deref v))
      (fun all => exportPolicy t all rows) r

def wrapperPolicy (a x : Words) (rows : Nat) (c : Code) : Option Tape → Prop :=
  if wrapperValid a x rows c then RBind (leavesPolicy a x rows) (fun leaves =>
    RBind (nativePolicy (alloc.vec.Vec.deref leaves) c) (fun p => seedPolicy a x rows p.1 p.2))
  else fun r => r=none

theorem export_functional (t all : Tape) (rows : Nat) : Functional (exportPolicy t all rows) := by
  intro r s hr hs
  obtain ⟨p,rfl,hp⟩ := hr
  obtain ⟨q,rfl,hq⟩ := hs
  exact congrArg some (alloc.vec.Vec.ext _ _ (hp.trans hq.symm))

theorem seed_functional (a x : Words) (rows : Nat) (t adj : Tape) : Functional (seedPolicy a x rows t adj) := by
  intro r s hr hs
  obtain ⟨p,hp,hpr⟩ := hr
  obtain ⟨q,hq,hqr⟩ := hs
  have he : p=q := alloc.vec.Vec.ext _ _ (hp.trans hq.symm)
  subst q
  exact rbind_functional (NativeExactMatvecActiveAllProof.array_functional a x _) (fun all => export_functional t all rows) r s hpr hqr

theorem wrapper_functional (a x : Words) (rows : Nat) (c : Code) : Functional (wrapperPolicy a x rows c) := by
  unfold wrapperPolicy
  split
  · apply rbind_functional (leaves_functional a x rows)
    intro z
    apply rbind_functional (native_functional _ c)
    intro p
    exact seed_functional a x rows p.1 p.2
  · intro r s hr hs; exact hr.trans hs.symm

/-- The wrapper's full call chain refines the independently specified
    row, forward/reverse, active-seed and export policies. -/
theorem wrapper_policy (a x : Words) (rows : Usize) (c : Code) :
    exact_matvec_ssa_extended_ad a x rows c ⦃ r => wrapperPolicy a x rows.val c r ⦄ := by
  unfold exact_matvec_ssa_extended_ad
  dsimp only
  split
  next h =>
    have hb : cap<rows.val := by change exact_ssa.MAX_NODES.val<rows.val at h; simpa only [cap_value] using h
    have hn : ¬ wrapperValid a x rows.val c := by unfold wrapperValid; omega
    simp [WP.spec_ok,wrapperPolicy,hn]
  next h =>
    have hr : rows.val≤cap := by have : ¬exact_ssa.MAX_NODES.val<rows.val := h; simpa only [cap_value,not_lt] using this
    split
    next h =>
      have hb : cap<x.length := by change exact_ssa.MAX_NODES.val<(Slice.len x).val at h; simpa only [cap_value,Slice.len_val] using h
      have hn : ¬ wrapperValid a x rows.val c := by unfold wrapperValid; omega
      simp [WP.spec_ok,wrapperPolicy,hn]
    next h =>
      have hx : x.length≤cap := by have : ¬exact_ssa.MAX_NODES.val<(Slice.len x).val := h; simpa only [cap_value,Slice.len_val,not_lt] using this
      split
      next h =>
        have hb : cap<a.length := by change exact_ssa.MAX_NODES.val<(Slice.len a).val at h; simpa only [cap_value,Slice.len_val] using h
        have hn : ¬ wrapperValid a x rows.val c := by unfold wrapperValid; omega
        simp [WP.spec_ok,wrapperPolicy,hn]
      next h =>
        have ha : a.length≤cap := by have : ¬exact_ssa.MAX_NODES.val<(Slice.len a).val := h; simpa only [cap_value,Slice.len_val,not_lt] using this
        split
        next h =>
          have hb : cap<c.length := by change exact_ssa.MAX_NODES.val<(Slice.len c).val at h; simpa only [cap_value,Slice.len_val] using h
          have hn : ¬ wrapperValid a x rows.val c := by unfold wrapperValid; omega
          simp [WP.spec_ok,wrapperPolicy,hn]
        next h =>
          have hc : c.length≤cap := by have : ¬exact_ssa.MAX_NODES.val<(Slice.len c).val := h; simpa only [cap_value,Slice.len_val,not_lt] using this
          have hmax : 3145728≤Usize.max := by rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
          apply WP.spec_bind (Usize.add_spec (x:=rows) (y:=Slice.len x) (by unfold cap at hr hx; scalar_tac))
          intro u hu
          have hu' : u.val=rows.val+x.length := hu
          apply WP.spec_bind (Usize.add_spec (x:=u) (y:=Slice.len a) (by unfold cap at hr hx ha; scalar_tac))
          intro v hv
          have hv' : v.val=rows.val+x.length+a.length := by rw [hv,hu',Slice.len_val]
          split
          next h =>
            have hb : cap<v.val := by change exact_ssa.MAX_NODES.val<v.val at h; simpa only [cap_value] using h
            have hn : ¬ wrapperValid a x rows.val c := by unfold wrapperValid; omega
            simp [WP.spec_ok,wrapperPolicy,hn]
          next h =>
            have hsum : v.val≤cap := by have : ¬exact_ssa.MAX_NODES.val<v.val := h; simpa only [cap_value,not_lt] using this
            apply WP.spec_bind (Usize.add_spec (x:=rows) (y:=Slice.len c) (by unfold cap at hr hc; scalar_tac))
            intro k hk
            have hk' : k.val=rows.val+c.length := hk
            split
            next h =>
              have hb : cap<k.val := by change exact_ssa.MAX_NODES.val<k.val at h; simpa only [cap_value] using h
              have hn : ¬ wrapperValid a x rows.val c := by unfold wrapperValid; omega
              simp [WP.spec_ok,wrapperPolicy,hn]
            next h =>
              have hsum' : k.val≤cap := by have : ¬exact_ssa.MAX_NODES.val<k.val := h; simpa only [cap_value,not_lt] using this
              have hm := Usize.checked_mul_bv_spec rows (Slice.len x)
              have hlen : a.length≤Usize.max := by scalar_tac
              cases he : Usize.checked_mul rows (Slice.len x) with
              | none =>
                rw [he] at hm
                have hn : ¬ wrapperValid a x rows.val c := by unfold wrapperValid; change rows.val*x.length>Usize.max at hm; omega
                simp [he,Aeneas.Std.lift,WP.spec_ok,wrapperPolicy,hn]
              | some n =>
                rw [he] at hm
                simp only [he,Aeneas.Std.lift]
                apply WP.spec_bind (Pₘ := fun o => o=some n) ((WP.spec_ok (some n)).mpr rfl)
                intro o ho; subst o
                dsimp only
                split
                next heq =>
                  have heq' : rows.val*x.length=a.length := by simpa only [Slice.len_val, heq] using hm.2.1.symm
                  have hvalid : wrapperValid a x rows.val c := ⟨heq',by omega,by omega⟩
                  simp only [wrapperPolicy,ite_eq_left hvalid]
                  apply WP.spec_bind (leaves_spec a x rows)
                  intro l hl
                  cases l with
                  | none => exact (WP.spec_ok _).mpr ⟨none,hl,rfl⟩
                  | some leaves =>
                    have hleaves : leaves.length=rows.val := hl.1
                    apply WP.spec_bind (run_spec (alloc.vec.Vec.deref leaves) c)
                    intro o ho
                    cases o with
                    | none => exact (WP.spec_ok _).mpr ⟨some leaves,hl,none,ho,rfl⟩
                    | some p =>
                      obtain ⟨t,adj⟩ := p
                      obtain ⟨hvalid',ht,hadj⟩ := policy_shape _ _ _ ho t adj rfl
                      have hd : (alloc.vec.Vec.deref leaves).length=leaves.length := by simp [alloc.vec.Vec.deref,Slice.from_val]
                      have hdl : (alloc.vec.Vec.deref adj).length=adj.length := by simp [alloc.vec.Vec.deref,Slice.from_val]
                      have htl : (alloc.vec.Vec.deref t).length=t.length := by simp [alloc.vec.Vec.deref,Slice.from_val]
                      have hrow : rows.val≤(alloc.vec.Vec.deref adj).length := by unfold size at ht; omega
                      apply WP.spec_bind (seed_spec (alloc.vec.Vec.deref adj) rows hrow)
                      intro seed hseed
                      have hdval : (alloc.vec.Vec.deref adj).val=adj.val := by simp [alloc.vec.Vec.deref,Slice.from_val]
                      rw [hdval] at hseed
                      have hseedlen : (alloc.vec.Vec.deref seed).length=rows.val := by
                        have hbound : rows.val≤adj.val.length := by change rows.val≤adj.length; omega
                        change (alloc.vec.Vec.deref seed).val.length=rows.val
                        rw [show (alloc.vec.Vec.deref seed).val=seed.val by simp [alloc.vec.Vec.deref,Slice.from_val],hseed,List.length_map,List.length_take,Nat.min_eq_left hbound]
                      apply WP.spec_bind (NativeExactMatvecActiveAllProof.array_policy a x (alloc.vec.Vec.deref seed))
                      intro arr harr
                      cases arr with
                      | none => exact (WP.spec_ok _).mpr ⟨some leaves,hl,some (t,adj),ho,seed,hseed,none,harr,rfl⟩
                      | some all =>
                        obtain ⟨_,hall,_,_⟩ := NativeExactMatvecActiveAllProof.array_policy_value _ _ _ _ harr all rfl
                        have halld : (alloc.vec.Vec.deref all).length=all.length := by simp [alloc.vec.Vec.deref,Slice.from_val]
                        have htpos : 0<(alloc.vec.Vec.deref t).length := by unfold valid size at hvalid'; unfold size at ht; omega
                        have hall' : all.length=rows.val+x.length+a.length := by simpa only [NativeExactMatvecActiveAllProof.count,hseedlen] using hall
                        have hrows : rows.val≤(alloc.vec.Vec.deref all).length := by omega
                        have hmax' : (alloc.vec.Vec.deref all).length-rows.val+1≤Usize.max := by unfold cap at hsum; omega
                        apply WP.spec_bind (export_spec (alloc.vec.Vec.deref t) (alloc.vec.Vec.deref all) rows htpos hrows hmax')
                        intro out hout
                        have he : out.val=t.val[t.length-1]! :: all.val.drop rows.val := by simpa only [htl,show (alloc.vec.Vec.deref t).val=t.val by simp [alloc.vec.Vec.deref,Slice.from_val],show (alloc.vec.Vec.deref all).val=all.val by simp [alloc.vec.Vec.deref,Slice.from_val]] using hout
                        exact (WP.spec_ok _).mpr ⟨some leaves,hl,some (t,adj),ho,seed,hseed,some all,harr,out,rfl,he⟩
                next heq =>
                  have hn' : rows.val*x.length≠a.length := by intro h; apply heq; exact UScalar.eq_of_val_eq (hm.2.1.trans h)
                  have hn : ¬wrapperValid a x rows.val c := by unfold wrapperValid; omega
                  simp [WP.spec_ok,wrapperPolicy,hn]

def wrapperPost (a x : Words) (rows : Nat) (c : Code) (r : Option Tape) : Prop :=
  ∀ out, r=some out → wrapperValid a x rows c ∧ out.length=1+x.length+a.length

theorem wrapper_policy_value (a x : Words) (rows : Nat) (c : Code) (r : Option Tape)
    (hp : wrapperPolicy a x rows c r) : wrapperPost a x rows c r := by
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
          obtain ⟨_,ht,hadj⟩ := policy_shape _ _ _ hp t adj rfl
          have hd : (alloc.vec.Vec.deref leaves).length=leaves.length := by simp [alloc.vec.Vec.deref,Slice.from_val]
          have hbound : rows≤adj.val.length := by change rows≤adj.length; unfold size at ht; omega
          have hseed : (alloc.vec.Vec.deref v).length=rows := by
            change (alloc.vec.Vec.deref v).val.length=rows
            rw [show (alloc.vec.Vec.deref v).val=v.val by simp [alloc.vec.Vec.deref,Slice.from_val],hv',List.length_map,List.length_take,Nat.min_eq_left hbound]
          obtain ⟨_,hlen,_,_⟩ := NativeExactMatvecActiveAllProof.array_policy_value _ _ _ _ hall arr rfl
          have he : arr.val.length=rows+x.length+a.length := by simpa only [NativeExactMatvecActiveAllProof.count,hseed] using hlen
          refine ⟨hv,?_⟩
          change out.val.length=1+x.length+a.length
          rw [hout,List.length_cons,List.length_drop,he]
          omega
  next => contradiction

theorem wrapper_complete (a x : Words) (rows : Usize) (c : Code) :
    CompletePolicyRefinement (exact_matvec_ssa_extended_ad a x rows c) (wrapperPolicy a x rows.val c) (wrapperPost a x rows.val c) := by
  apply complete_policy_refinement _ (wrapper_functional a x rows.val c)
  exact WP.spec_mono (wrapper_policy a x rows c) (fun r hr => ⟨hr,wrapper_policy_value _ _ _ _ _ hr⟩)

end AxiomADResearch.NativeExactMatvecSsaExtendedWrapperProof
