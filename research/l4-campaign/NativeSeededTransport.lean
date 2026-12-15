import NativeSeededWrapperProof

/-! Lift arbitrary successful-core contracts through the exact native wrapper.
    The core postcondition is an explicit theorem argument, never an axiom.
    This is a reusable bridge, not on its own a numerical certification. -/
namespace AxiomAD.L4Campaign.NativeSeededTransport
open Aeneas Aeneas.Std Result native_guards
open AxiomAD.L4Campaign.NativeSeedPolicy AxiomAD.L4Campaign.NativeWorkspace
open NativeSeededWrapper
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev CorePost := Inputs → Output → Prop

-- A dependent-index version of the already verified list projection law.
theorem project_get {T : Type} (z : T) (a : List Bool) (ys : List T) (i : Nat)
    (hi : i < ys.length) (hj : i < (ActivityComposition.project z a ys).length) :
    (ActivityComposition.project z a ys)[i] = if a[i]? = some false then z else ys[i] := by
  have he := ActivityComposition.project_index z a ys i
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi] at he
  cases h : a[i]? with
  | none => simpa [h] using he
  | some b => cases b <;> simpa [h] using he

noncomputable def transportPost (x : Inputs) (a : Slice Bool) (c : Code) (s : Inputs)
    (Q : CorePost) (out : Output) : Prop :=
  tapeAdmitted x.length a.length c.length s.length ∧
  ∃ (v : InputVec) (core : Output), maskReference x a = some v ∧
    Q (alloc.vec.Vec.deref v) core ∧ core.2.length = x.length+c.length ∧
    out.1 = core.1 ∧ out.2.val = ActivityComposition.project (zeroWord,zeroWord) a.val core.2.val

/-- After a successful, shape-correct core execution, the wrapper adds no
    further projection rejection. All core failures are preserved by the
    exact wrapper equality, and the successful postcondition is transported
    without replacing the rounded result with an idealized real result. -/
theorem wrapper_transport (x : Inputs) (a : Slice Bool) (c : Code) (s : Inputs) (Q : CorePost)
    (hcore : ∀ m : Inputs, denseCore m c s ⦃ r => ∀ o, r = some o →
        Q m o ∧ o.2.length = m.length+c.length ⦄) :
    rounded_ssa.seeded.seeded_ad x a c s ⦃ r => ∀ out, r = some out → transportPost x a c s Q out ⦄ := by
  classical
  rw [seeded_wrapper_exact]
  unfold wrapperReference
  split
  next ha =>
    cases hm : maskReference x a with
    | none => exact (WP.spec_ok _).mpr (by intro o ho; contradiction)
    | some v =>
      have hl := mask_reference_length x a v hm
      have hmLen : (alloc.vec.Vec.deref v).length = x.length := by simpa [alloc.vec.Vec.deref,Slice.from_val] using hl
      apply WP.spec_bind (hcore (alloc.vec.Vec.deref v))
      intro o ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by intro y hy; contradiction)
      | some r =>
        obtain ⟨tr,adj⟩ := r
        obtain ⟨hq,hj⟩ := ho (tr,adj) rfl
        have hj' : adj.length = x.length+c.length := hj.trans (by rw [hmLen])
        have hproj : projectionAdmitted a adj := by
          unfold projectionAdmitted
          rw [hj']
          obtain ⟨hlen,_,hbound,_⟩ := ha
          exact ⟨by omega, hbound⟩
        dsimp only
        unfold projectReference
        rw [ite_eq_left hproj]
        apply (WP.spec_ok _).mpr
        intro y hy
        cases hy
        refine ⟨ha,v,(tr,adj),hm,hq,hj',rfl,?_⟩
        change (alloc.vec.Vec.from (ActivityComposition.project (zeroWord,zeroWord) a.val adj.val) _).val = _
        rw [alloc.vec.Vec.from_val]
  next => exact (WP.spec_ok _).mpr (by intro y hy; contradiction)

end AxiomAD.L4Campaign.NativeSeededTransport
