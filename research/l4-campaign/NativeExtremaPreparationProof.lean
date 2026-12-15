import StructuredMatrixGridProof
import StructuredSelectionProof
import StructuredWorkspaceProof

namespace AxiomAD.L4Campaign.NativeExtremaPreparation
open Aeneas Aeneas.Std Result extrema_preparation
open AxiomAD.L4Campaign.MatrixGrid (keysAdmitted keysPost keyPrefix finite_keys_spec)
open AxiomAD.L4Campaign.StructuredSelection (uniqueMin strictMin admitted selectionPost unique_min_key_spec)
open AxiomAD.L4Campaign.StructuredWorkspace (seedPost seedAdmitted seedAt selected_seed_spec)
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- Independent positional strict minimum over the decoded finite key list.
-- The maximum policy reverses keys before this comparison.
def strictWinner (ks : List Nat) (b : Nat) : Prop :=
  b < ks.length ∧ ∃ v, ks[b]? = some v ∧
    ∀ j w, j < ks.length → j ≠ b → ks[j]? = some w → v < w

private theorem unique_map (ks : List U64) (b : Nat) :
    uniqueMin ks ks.length b ↔ strictWinner (ks.map (fun k => k.val)) b := by
  constructor
  · intro ⟨hb,v,hv,hs⟩
    refine ⟨by simpa using hb,v.val,?_,?_⟩
    · simp [hv]
    · intro j w hj hne hw
      rw [List.length_map] at hj
      rw [List.getElem?_map] at hw
      cases h : ks[j]? with
      | none => simp [h] at hw
      | some x =>
        simp [h] at hw
        rw [←hw]
        exact hs j x hj hne h
  · intro ⟨hb,v,hv,hs⟩
    rw [List.length_map] at hb
    rw [List.getElem?_map] at hv
    cases h : ks[b]? with
    | none => simp [h] at hv
    | some x =>
      simp [h] at hv
      refine ⟨hb,x,h,?_⟩
      intro j w hj hne hw
      have hm : (ks.map (fun k => k.val))[j]? = some w.val := by simp [hw]
      have hh := hs j w.val (by simpa using hj) hne hm
      rwa [←hv] at hh

def referenceKeys (xs : List structured_matrix_grid.KeyInput) (maximum : Bool) : List Nat :=
  keyPrefix xs maximum xs.length

def prepareAdmitted (xs : List structured_matrix_grid.KeyInput) (activeLen : Nat) (maximum : Bool) : Prop :=
  xs.length = activeLen ∧ keysAdmitted xs maximum ∧ ∃ b, strictWinner (referenceKeys xs maximum) b

def preparePost {T : Type} (xs : List structured_matrix_grid.KeyInput) (activeLen : Nat)
    (maximum : Bool) (weight zero : T) (out : Option (Usize × alloc.vec.Vec T)) : Prop :=
  match out with
  | none => ¬ prepareAdmitted xs activeLen maximum
  | some (b,seeds) => xs.length = activeLen ∧ keysAdmitted xs maximum ∧
      strictWinner (referenceKeys xs maximum) b.val ∧ seeds.length = xs.length ∧
      ∀ j < xs.length, seeds.val[j]? = some (seedAt b.val weight zero j)

/-- The actual extracted wrapper has the exact mathematical admission and
    one-hot seed relation. The generic seed payload's numerical validity
    is checked separately by the downstream rounded AD core. -/
theorem prepare_extremum_spec {T : Type} (copy : core.marker.Copy T)
    (xs : Slice structured_matrix_grid.KeyInput) (activeLen : Usize)
    (maximum : Bool) (weight zero : T) :
    prepare_extremum copy xs activeLen maximum weight zero ⦃ r =>
      preparePost xs.val activeLen.val maximum weight zero r ⦄ := by
  unfold prepare_extremum
  dsimp only
  split
  next h =>
    apply (WP.spec_ok _).mpr
    intro ha
    have hl := ha.1
    change xs.length = activeLen.val at hl
    scalar_tac
  next h =>
    have hl : xs.val.length = activeLen.val := by change xs.length = activeLen.val; scalar_tac
    apply WP.spec_bind (finite_keys_spec xs maximum)
    intro o ho
    cases o with
    | none =>
      apply (WP.spec_ok _).mpr
      intro ha
      exact ho ha.2.1
    | some keys =>
      obtain ⟨ha,hkeys⟩ := ho
      have hk : keys.val.map (fun k => k.val) = referenceKeys xs.val maximum := hkeys
      have hlen : keys.val.length = xs.val.length := by
        have he := congrArg List.length hk
        simpa [referenceKeys,keyPrefix] using he
      have hadm : admitted keys.val := by
        rw [admitted,hlen]
        exact ⟨ha.1,ha.2.1⟩
      apply WP.spec_bind (unique_min_key_spec (alloc.vec.Vec.deref keys))
      intro selected hs
      simp only [alloc.vec.Vec.deref,Slice.from_val] at hs
      cases selected with
      | none =>
        apply (WP.spec_ok _).mpr
        intro hp
        obtain ⟨b,hb⟩ := hp.2.2
        apply hs
        refine ⟨hadm,b,(unique_map keys.val b).mpr ?_⟩
        rw [hk]
        exact hb
      | some b =>
        have hw : strictWinner (referenceKeys xs.val maximum) b.val := by
          rw [←hk]
          exact (unique_map keys.val b.val).mp hs.2
        have hbound : b.val < xs.val.length := by
          have hb := hs.2.1
          omega
        have hseed : seedAdmitted xs.len.val b.val := by
          change seedAdmitted xs.val.length b.val
          exact ⟨ha.1,ha.2.1,hbound⟩
        apply WP.spec_bind (selected_seed_spec copy xs.len b weight zero)
        intro seeds hseeds
        cases seeds with
        | none => exact False.elim (hseeds hseed)
        | some s =>
          exact (WP.spec_ok _).mpr ⟨hl,ha,hw,hseeds.2.1,hseeds.2.2⟩

end AxiomAD.L4Campaign.NativeExtremaPreparation
