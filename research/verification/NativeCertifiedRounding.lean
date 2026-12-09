import NativeCertifiedWord
import NativeBinary64OperationRounding

namespace AxiomADResearch.NativeCertifiedRounding
open Aeneas Aeneas.Std Result native_guards NativeCertifiedWord NativeBinary64Dispatch NativeBinary64Rounding NativeBinary64OperationRounding
universe u
variable {P : Type u}

/-- The arithmetic carrier can return a certified word or a rejection, never
    an unchecked candidate, even for an arbitrary total candidate provider. -/
theorem certified_step_nearest (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64)
    (h : ProviderTotal inst emit) (provider : P) (op : U8) (a b c : Option U64) :
    certified_step inst provider op a b c ⦃ r => r.provider = provider ∧ ∀ w, r.word = some w →
      ∃ x y z, a = some x ∧ b = some y ∧ c = some z ∧
        wordCertificate op.val x.val y.val z.val w.val ∧
        nearestEven (exactMagnitude op.val x.val y.val z.val) (magnitudeIndex w.val) ⦄ := by
  apply WP.spec_mono (certified_step_spec inst emit h provider op a b c)
  intro r hr
  refine ⟨hr.1,?_⟩
  intro w hw
  obtain ⟨x,y,z,hx,hy,hz,hc⟩ := hr.2 w hw
  exact ⟨x,y,z,hx,hy,hz,hc,word_certificate_nearest _ _ _ _ _ hc⟩
end AxiomADResearch.NativeCertifiedRounding
