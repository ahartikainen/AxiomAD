import NativeExactSsaExtendedReverse

namespace AxiomADResearch.NativeExactSsaExtendedAdmission
open Aeneas Aeneas.Std Result native_guards
open NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof (Pair)
open NativeExactMatvecProof (Words)
open NativeExactSsaForwardProof (Tape cap cap_value)
open NativeExactSsaReverseProof (initial initial_length)
open NativeExactSsaExtendedTraversal NativeExactSsaExtendedReverse
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev Output := List Pair × List Pair
abbrev size (x : Words) (c : Code) := x.length+c.length
abbrev valid (x : Words) (c : Code) : Prop := 0 < size x c ∧ size x c ≤ cap

def adPolicy (x : Words) (c : Code) (r : Option Output) : Prop :=
  if valid x c then RBind (inputPrefix x x.length) (fun tr =>
    RBind (forwardPrefix tr c c.length) (fun f =>
      RBind (reversePolicy x.length f.2 (initial (size x c))) (fun a => Return (f.1,a)))) r
  else r=none

theorem policy_functional (x : Words) (c : Code) : Functional (adPolicy x c) := by
  unfold adPolicy
  split
  · apply rbind_functional (input_functional x x.length); intro t
    apply rbind_functional (forward_functional t c c.length); intro f
    exact rbind_functional (reverse_policy_functional _ _ _) (fun _ => return_functional _)
  · intro r s hr hs; exact hr.trans hs.symm

theorem run_spec (x : Words) (c : Code) : exact_ssa_extended.exact_ssa_extended_ad x c ⦃ r => adPolicy x c (r.map (fun v => (v.1.val,v.2.val))) ⦄ := by
  unfold exact_ssa_extended.exact_ssa_extended_ad
  dsimp only
  split
  next h =>
    have hb : cap < x.length := by change exact_ssa.MAX_NODES.val < (Slice.len x).val at h; simpa only [Slice.len_val,cap_value] using h
    have hn : ¬ valid x c := by unfold valid size; omega
    simp [WP.spec_ok,adPolicy,hn]
  next h =>
    have hx : x.length ≤ cap := by have : ¬ exact_ssa.MAX_NODES.val < (Slice.len x).val := h; simpa only [Slice.len_val,cap_value,not_lt] using this
    split
    next h =>
      have hb : cap < c.length := by change exact_ssa.MAX_NODES.val < (Slice.len c).val at h; simpa only [Slice.len_val,cap_value] using h
      have hn : ¬ valid x c := by unfold valid size; omega
      simp [WP.spec_ok,adPolicy,hn]
    next h =>
      have hc : c.length ≤ cap := by have : ¬ exact_ssa.MAX_NODES.val < (Slice.len c).val := h; simpa only [Slice.len_val,cap_value,not_lt] using this
      have hmax : 2097152 ≤ Usize.max := by
        rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
      apply WP.spec_bind (Usize.add_spec (x:=Slice.len x) (y:=Slice.len c) (by unfold cap at hx hc; scalar_tac))
      intro total ht
      have ht' : total.val=size x c := ht
      split
      next h =>
        have hz : total.val=0 := by scalar_tac
        have hn : ¬ valid x c := by unfold valid; omega
        simp [WP.spec_ok,adPolicy,hn]
      next h =>
        have hp : 0 < total.val := by scalar_tac
        split
        next h' =>
          have hb : cap < total.val := by change exact_ssa.MAX_NODES.val < total.val at h'; simpa only [cap_value] using h'
          have hn : ¬ valid x c := by unfold valid; omega
          simp [WP.spec_ok,adPolicy,hn]
        next h' =>
          have hb : total.val ≤ cap := by have : ¬ exact_ssa.MAX_NODES.val < total.val := h'; simpa only [cap_value,not_lt] using this
          have hv : valid x c := ⟨by omega,by omega⟩
          simp only [adPolicy,ite_eq_left hv]
          apply WP.spec_bind (input_spec x)
          intro o ho
          cases o with
          | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
          | some tr =>
            have hlen : tr.length=x.length := input_length x _ _ ho
            apply WP.spec_bind (forward_spec tr c (by unfold size at ht'; omega))
            intro o ho'
            cases o with
            | none => exact (WP.spec_ok _).mpr ⟨some tr.val,ho,none,ho',rfl⟩
            | some f =>
              apply WP.spec_bind (initial_spec total)
              intro a ha
              apply WP.spec_bind (reverse_spec (Slice.len x) (alloc.vec.Vec.deref f.2) a)
              intro o hr
              have hd : (alloc.vec.Vec.deref f.2).val=f.2.val := by simp [alloc.vec.Vec.deref,Slice.from_val]
              rw [hd,ha,ht',Slice.len_val] at hr
              cases o with
              | none => exact (WP.spec_ok _).mpr ⟨some tr.val,ho,some (f.1.val,f.2.val),ho',none,hr,rfl⟩
              | some v => exact (WP.spec_ok _).mpr ⟨some tr.val,ho,some (f.1.val,f.2.val),ho',some v.val,hr,rfl⟩

/-- Lift the word-list policy to the actual returned vector types. -/
def nativePolicy (x : Words) (c : Code) (r : Option (Tape×Tape)) : Prop :=
  adPolicy x c (r.map (fun v => (v.1.val,v.2.val)))

theorem native_functional (x : Words) (c : Code) : Functional (nativePolicy x c) := by
  intro r s hr hs
  have he := policy_functional x c _ _ hr hs
  cases r with
  | none => cases s <;> simp_all
  | some r =>
    cases s with
    | none => contradiction
    | some s =>
      have hp := Option.some.inj he
      exact congrArg some (Prod.ext (alloc.vec.Vec.ext _ _ (congrArg Prod.fst hp)) (alloc.vec.Vec.ext _ _ (congrArg Prod.snd hp)))

def shapePost (x : Words) (c : Code) (r : Option (Tape×Tape)) : Prop :=
  ∀ t a, r=some (t,a) → valid x c ∧ t.length=size x c ∧ a.length=t.length

theorem policy_shape (x : Words) (c : Code) (r : Option (Tape×Tape))
    (hr : nativePolicy x c r) : shapePost x c r := by
  intro t a he; subst r
  unfold nativePolicy adPolicy at hr
  split at hr
  next hv =>
    obtain ⟨o,ho,h⟩ := hr
    cases o with
    | none => contradiction
    | some tr =>
      obtain ⟨p,hp,h⟩ := h
      cases p with
      | none => contradiction
      | some f =>
        obtain ⟨q,hq,h⟩ := h
        cases q with
        | none => contradiction
        | some adj =>
          have he : (t.val,a.val)=(f.1,adj) := Option.some.inj h
          have ht : t.val=f.1 := congrArg Prod.fst he
          have ha : a.val=adj := congrArg Prod.snd he
          have hl := input_length x _ _ ho
          have hfl := forward_lengths tr c _ _ hp
          unfold reversePolicy at hq
          split at hq
          next hvalid =>
            have hal := reverse_length _ _ _ _ _ hq
            refine ⟨hv,?_,?_⟩
            · change t.val.length=size x c
              rw [ht,hfl.1,hl]
            · change a.val.length=t.val.length
              rw [ha,hal,initial_length,ht,hfl.1,hl]
          next => contradiction
  next => contradiction

/-- Complete native admission and shape refinement, not yet a classical
    derivative theorem. There are no caller domain or success assumptions. -/
theorem admission_complete (x : Words) (c : Code) :
    CompletePolicyRefinement (exact_ssa_extended.exact_ssa_extended_ad x c) (nativePolicy x c) (shapePost x c) := by
  apply complete_policy_refinement _ (native_functional x c)
  exact WP.spec_mono (run_spec x c) (fun r hr => ⟨hr,policy_shape x c r hr⟩)

end AxiomADResearch.NativeExactSsaExtendedAdmission
