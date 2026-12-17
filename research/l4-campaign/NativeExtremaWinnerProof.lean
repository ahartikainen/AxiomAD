import NativeExtremaPreparationProof

namespace AxiomAD.L4Campaign.NativeExtremaPreparation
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

end AxiomAD.L4Campaign.NativeExtremaPreparation
