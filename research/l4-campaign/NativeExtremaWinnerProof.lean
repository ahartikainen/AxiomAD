import NativeExtremaPreparationProof

namespace AxiomAD.L4Campaign.NativeExtremaPreparation
open Aeneas Aeneas.Std
set_option autoImplicit false

/-- The strict winner is unique, independently of the seed payload and AD core. -/
theorem strictWinner_unique (ks : List Nat) (a b : Nat)
    (ha : strictWinner ks a) (hb : strictWinner ks b) : a = b := by
  obtain ⟨haBound, va, hva, haStrict⟩ := ha
  obtain ⟨hbBound, vb, hvb, hbStrict⟩ := hb
  by_contra hne
  have hab := haStrict b vb hbBound (Ne.symm hne) hvb
  have hba := hbStrict a va haBound hne hva
  omega

/-- A tie with the selected key rules out a strict winner at that index. -/
theorem strictWinner_no_tie (ks : List Nat) (b j v : Nat)
    (hb : strictWinner ks b) (hj : j < ks.length) (hne : j ≠ b)
    (hvb : ks[b]? = some v) (hvj : ks[j]? = some v) : False := by
  obtain ⟨_, w, hw, hs⟩ := hb
  have he : w = v := Option.some.inj (hw.symm.trans hvb)
  have hlt := hs j v hj hne hvj
  omega

/-- A successful preparation cannot select two different indices, even
    when the seed payloads differ. -/
theorem preparePost_selected_unique {T : Type}
    (xs : List extrema_preparation.structured_matrix_grid.KeyInput)
    (activeLen : Nat) (maximum : Bool) (weight zero : T)
    (a b : Usize) (sa sb : alloc.vec.Vec T)
    (ha : preparePost xs activeLen maximum weight zero (some (a, sa)))
    (hb : preparePost xs activeLen maximum weight zero (some (b, sb))) :
    a.val = b.val := by
  exact strictWinner_unique (referenceKeys xs maximum) a.val b.val
    ha.2.2.1 hb.2.2.1

/-- A successful preparation implies the independent admission predicate. -/
theorem preparePost_success_admitted {T : Type}
    (xs : List extrema_preparation.structured_matrix_grid.KeyInput)
    (activeLen : Nat) (maximum : Bool) (weight zero : T)
    (b : Usize) (seeds : alloc.vec.Vec T)
    (h : preparePost xs activeLen maximum weight zero (some (b, seeds))) :
    prepareAdmitted xs activeLen maximum := by
  exact ⟨h.1, h.2.1, b.val, h.2.2.1⟩

end AxiomAD.L4Campaign.NativeExtremaPreparation
