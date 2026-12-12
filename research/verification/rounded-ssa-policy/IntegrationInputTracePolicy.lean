import NativeRoundedReverse
import BankInputPairAdmission

/-! Exploratory integration of exact rounded execution policies. No new official L4 certificate. -/
namespace AxiomADBatch.ScalarIntegration04
open AxiomADResearch
open Aeneas Aeneas.Std Result ControlFlow native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open AxiomADBatch.L4Bank1

/-- Pure list input initialization, including rejection of either nonfinite
    component. The prefix contains exactly the input pairs already visited. -/
noncomputable def inputListRef (x : Inputs) : Nat → Nat → List Pair → Option (List Pair)
  | 0, _, tr => some tr
  | fuel+1, i, tr =>
    (x.val[i]?).bind (fun a => (inputPairRef a).bind (fun p =>
      inputListRef x fuel (i+1) (tr++[p])))

theorem input_trace_policy (x : Inputs) : rounded_ssa.input_trace x ⦃ r =>
    r.map (fun v => v.val) = inputListRef x x.length 0 [] ⦄ := by
  unfold rounded_ssa.input_trace rounded_ssa.input_trace_loop
  apply loop.spec_decr_nat (fun p : Tape × Usize => x.length-p.2.val)
    (fun p => p.2.val ≤ x.length ∧ p.1.length=p.2.val ∧
      inputListRef x (x.length-p.2.val) p.2.val p.1.val = inputListRef x x.length 0 []) _ _ _ ?_ ?_
  · rintro ⟨tr,i⟩ ⟨hi,hl,hm⟩
    dsimp only at hi hl hm ⊢
    unfold rounded_ssa.input_trace_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < x.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec x i hb)
      intro a ha
      have hg : x.val[i.val]? = some a := by
        rw [List.getElem?_eq_getElem (show i.val<x.val.length from hb),ha]
      have hfuel : x.length-i.val=(x.length-(i.val+1))+1 := by omega
      have hstep : inputListRef x (x.length-i.val) i.val tr.val =
          (pointRef a.value).bind (fun v => (pointRef a.direction).bind (fun d =>
            inputListRef x (x.length-(i.val+1)) (i.val+1) (tr.val++[(v,d)]))) := by
        simp only [hfuel,inputListRef,hg,Option.bind_some,inputPairRef]
        cases pointRef a.value <;> cases pointRef a.direction <;> rfl
      rw [hstep] at hm
      apply WP.spec_bind (point_policy a.value)
      intro o ho
      rw [← ho] at hm
      cases o with
      | none =>
        simp only [Option.bind_none] at hm
        exact (WP.spec_ok _).mpr hm
      | some v =>
        simp only [Option.bind_some] at hm
        apply WP.spec_bind (point_policy a.direction)
        intro od hd
        rw [← hd] at hm
        cases od with
        | none =>
          simp only [Option.bind_none] at hm
          exact (WP.spec_ok _).mpr hm
        | some d =>
          simp only [Option.bind_some] at hm
          apply WP.spec_bind (alloc.vec.Vec.push_spec tr (v,d) (by scalar_tac))
          intro tr' ht
          apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
          intro j hj
          have hj' : j.val=i.val+1 := by scalar_tac
          apply (WP.spec_ok _).mpr
          dsimp only
          refine ⟨⟨by omega,?_,?_⟩,by omega⟩
          · change tr'.val.length=j.val
            rw [ht,List.length_append,List.length_singleton,show tr.val.length=i.val from hl,hj']
          · rw [hj',ht]
            exact hm
    next h =>
      have he : i.val=x.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [he,Nat.sub_self,inputListRef,Option.map_some] using hm)
  · exact ⟨Nat.zero_le _,rfl,rfl⟩

end AxiomADBatch.ScalarIntegration04
