import SeededActivitySupport
import ActivityComposition

namespace AxiomAD.L4Campaign.NativeSeededWrapper
open Aeneas Aeneas.Std Result native_guards native_guards.exact_matvec
open AxiomAD.L4Campaign.NativeSeedPolicy AxiomAD.L4Campaign.NativeWorkspace
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Inputs := Slice ActiveWord
abbrev Code := Slice exact_ssa_extended.Instruction
abbrev Pair := rounded_ssa.BoundedWord × rounded_ssa.BoundedWord
abbrev Tape := alloc.vec.Vec Pair
abbrev Output := Tape × Tape

private theorem exact_result {T : Type} (m : Result T) (v : T)
    (h : m ⦃ r => r = v ⦄) : m = ok v := by
  cases m <;> simp_all

def maskList (x : Inputs) (a : Slice Bool) : List ActiveWord :=
  List.zipWith (fun w flag => {w with direction := if flag then w.direction else 0#u64}) x.val a.val

private theorem maskList_bound (x : Inputs) (a : Slice Bool) :
    (maskList x a).length ≤ Usize.max := by
  simp [maskList,List.length_zipWith]

noncomputable def maskReference (x : Inputs) (a : Slice Bool) : Option InputVec := by
  classical
  exact if maskAdmitted x a then some (alloc.vec.Vec.from (maskList x a) (maskList_bound x a)) else none

theorem mask_exact (x : Inputs) (a : Slice Bool) :
    rounded_ssa.seeded.mask_inputs x a = ok (maskReference x a) := by
  apply exact_result
  apply WP.spec_mono (mask_inputs_spec x a)
  intro o h
  cases o with
  | none => simp [maskReference,show ¬ maskAdmitted x a from h]
  | some v =>
    obtain ⟨ha,hl,hidx⟩ := h
    simp only [maskReference,ite_eq_left ha,Option.some.injEq]
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    rw [alloc.vec.Vec.from_val]
    apply List.ext_getElem?
    intro i
    change v.val.length = x.val.length at hl
    have he : x.val.length = a.val.length := ha.1
    by_cases hi : i < x.length
    · rw [hidx i hi]
      simp only [maskedAt,maskList,List.getElem?_zipWith]
      cases x.val[i]? <;> cases a.val[i]? <;> rfl
    · have hnone : v.val[i]? = none := List.getElem?_eq_none (by change ¬ i < x.val.length at hi; omega)
      rw [hnone]
      symm
      apply List.getElem?_eq_none
      rw [maskList,List.length_zipWith,he,Nat.min_self]
      exact he ▸ Nat.le_of_not_gt hi

theorem mask_reference_length (x : Inputs) (a : Slice Bool) (v : InputVec)
    (h : maskReference x a = some v) : v.length = x.length := by
  classical
  unfold maskReference at h
  split at h
  next ha =>
    cases h
    simp [maskList,List.length_zipWith,ha.1]
  next => contradiction

noncomputable def projectReference {T : Type} (a : Slice Bool) (v : alloc.vec.Vec T) (z : T) : Option (alloc.vec.Vec T) := by
  classical
  exact if projectionAdmitted a v then some (alloc.vec.Vec.from
    (ActivityComposition.project z a.val v.val) (by rw [ActivityComposition.project_length]; exact v.property)) else none

theorem projection_exact {T : Type} (copy : core.marker.Copy T)
    (a : Slice Bool) (v : alloc.vec.Vec T) (z : T) :
    rounded_ssa.seeded.project_inactive copy a v z = ok (projectReference a v z) := by
  apply exact_result
  apply WP.spec_mono (project_inactive_spec copy a v z)
  intro o h
  cases o with
  | none => simp [projectReference,show ¬ projectionAdmitted a v from h]
  | some r =>
    obtain ⟨ha,_,hidx⟩ := h
    simp only [projectReference,ite_eq_left ha,Option.some.injEq]
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    rw [alloc.vec.Vec.from_val]
    apply List.ext_getElem?
    intro i
    rw [hidx i,ActivityComposition.project_index]
    rfl

-- Compose the real rounded native core functions, in the same types and
-- namespace as their registered extraction. The independent wrapper model
-- replaces only the shape guard and mask/project loops with list relations.
noncomputable def denseCore (x : Inputs) (c : Code) (seeds : Inputs) : Result (Option (Tape × Tape)) :=
  if seeds.length ≠ x.length+c.length ∨ x.length+c.length = 0 ∨
    exact_ssa.MAX_NODES.val < x.length+c.length then ok none
  else rounded_ssa.input_trace seeds >>= fun init =>
    match init with
    | none => ok none
    | some adj => rounded_ssa.forward x c >>= fun f =>
      match f with
      | none => ok none
      | some (tr, edges) => rounded_ssa.reverse (Slice.len x) (alloc.vec.Vec.deref edges) adj >>= fun a =>
        match a with
        | none => ok none
        | some out => ok (some (tr,out))

def zeroWord : rounded_ssa.BoundedWord := {estimate := 0#u64, lower := 0#u64, upper := 0#u64}

noncomputable def wrapperReference (x : Inputs) (a : Slice Bool) (c : Code) (s : Inputs) : Result (Option Output) := by
  classical
  exact if tapeAdmitted x.length a.length c.length s.length then
    match maskReference x a with
    | none => ok none
    | some v => denseCore (alloc.vec.Vec.deref v) c s >>= fun core =>
      match core with
      | none => ok none
      | some (tr, adj) => ok ((projectReference a adj (zeroWord,zeroWord)).map fun out => (tr,out))
  else ok none

-- Exact wrapper correspondence includes every admission/rejection path;
-- native core failures are preserved as Result failures, not assumed away.
theorem seeded_wrapper_exact (x : Inputs) (a : Slice Bool) (c : Code) (s : Inputs) :
    rounded_ssa.seeded.seeded_ad x a c s = wrapperReference x a c s := by
  classical
  have ht := tape_len_spec (Slice.len x) (Slice.len a) (Slice.len c) (Slice.len s)
  unfold rounded_ssa.seeded.seeded_ad wrapperReference
  dsimp only
  cases he : rounded_ssa.seeded.seed_policy.tape_len (Slice.len x) (Slice.len a) (Slice.len c) (Slice.len s) with
  | div => rw [he] at ht; simp at ht
  | vis e k => rw [he] at ht; simp at ht
  | ret o =>
    rw [he] at ht
    have ht' := (WP.spec_ok o).mp ht
    cases o with
    | none =>
      have hn : ¬ tapeAdmitted x.length a.length c.length s.length := by simpa [tapePost] using ht'
      simp [hn]
    | some t =>
      have ha : tapeAdmitted x.length a.length c.length s.length := by simpa [tapePost] using ht'.1
      rw [ite_eq_left ha]
      simp only [bind_ok]
      rw [mask_exact]
      simp only [bind_ok]
      cases hm : maskReference x a with
      | none => rfl
      | some v =>
        have hl := mask_reference_length x a v hm
        have hs : (alloc.vec.Vec.deref v).length = x.length := by simpa [alloc.vec.Vec.deref,Slice.from_val] using hl
        have heq : Slice.len (alloc.vec.Vec.deref v) = Slice.len x := by scalar_tac
        obtain ⟨_,hp,hcap,hslen⟩ := ha
        have hcap' : x.length+c.length ≤ exact_ssa.MAX_NODES.val := by simpa [NativeSeedPolicy.limit,exact_ssa.MAX_NODES] using hcap
        dsimp only
        unfold denseCore
        rw [ite_eq_right (by omega : ¬ (s.length ≠ (alloc.vec.Vec.deref v).length+c.length ∨
          (alloc.vec.Vec.deref v).length+c.length = 0 ∨ exact_ssa.MAX_NODES.val < (alloc.vec.Vec.deref v).length+c.length))]
        rw [heq]
        -- Use monad associativity, not a totality assumption about the
        -- rounded core. Errors and divergence are retained by congruence.
        rw [bind_assoc]
        apply congrArg (fun k => rounded_ssa.input_trace s >>= k)
        funext init
        cases init with
        | none => simp
        | some adj =>
          dsimp only
          rw [bind_assoc]
          apply congrArg (fun k => rounded_ssa.forward (alloc.vec.Vec.deref v) c >>= k)
          funext f
          cases f with
          | none => simp
          | some pair =>
            obtain ⟨tr,edges⟩ := pair
            dsimp only
            rw [bind_assoc]
            apply congrArg (fun k => rounded_ssa.reverse (Slice.len x) (alloc.vec.Vec.deref edges) adj >>= k)
            funext rev
            cases rev with
            | none => simp
            | some out =>
              simp only [rounded_ssa.constant,bind_ok]
              change (do let p ← rounded_ssa.seeded.project_inactive (BuiltinCopy Pair) a out (zeroWord,zeroWord); match p with | none => ok none | some v => ok (some (tr,v))) = _
              rw [projection_exact]
              cases hpj : projectReference a out (zeroWord,zeroWord) <;> simp [hpj]

end AxiomAD.L4Campaign.NativeSeededWrapper
