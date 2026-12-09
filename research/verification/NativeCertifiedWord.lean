import NativeBinary64Dispatch
import NativeV4ScalarFormula
import NativeGuardsProof

namespace AxiomADResearch.NativeCertifiedWord
open Aeneas Aeneas.Std Result native_guards NativeBinary64Dispatch NativeV4ScalarFormula

universe u
variable {P : Type u}

/-- The only candidate-provider premise is total return of a word. No
    correctness, finiteness or rounding property is assumed. -/
def ProviderTotal (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64) : Prop :=
  ∀ provider op a b c, inst.candidate provider op a b c = ok (emit provider op a b c)

def certifiedPost (provider : P) (op : U8) (a b c : Option U64) (r : CertifiedWord P) : Prop :=
  r.provider = provider ∧ ∀ w, r.word = some w →
    ∃ x y z, a = some x ∧ b = some y ∧ c = some z ∧ wordCertificate op.val x.val y.val z.val w.val

theorem certified_literal_spec (inst : WordCandidate P) (provider : P) (w : U64) :
    certified_literal inst provider w ⦃ r => r.provider = provider ∧
      r.word = if w.val / 4503599627370496 % 2048 ≠ 2047 then some w else none ⦄ := by
  unfold certified_literal
  apply WP.spec_bind (AxiomADResearch.NativeGuards.finite_word_spec w)
  intro b hb
  rw [hb]
  split <;> simp_all

theorem certified_step_spec (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64)
    (h : ProviderTotal inst emit) (provider : P) (op : U8) (a b c : Option U64) :
    certified_step inst provider op a b c ⦃ r => certifiedPost provider op a b c r ⦄ := by
  unfold certified_step
  cases a <;> cases b <;> cases c <;> simp [certifiedPost]
  rename_i a b c
  have hc : inst.candidate provider op a b c ⦃ w => w = emit provider op a b c ⦄ := by
    rw [h provider op a b c]
    simp
  apply WP.spec_bind hc
  intro out ho
  subst out
  apply WP.spec_bind (certify_scalar_word_spec op a b c (emit provider op a b c))
  intro r hr
  cases r <;> simp_all

/-- A successful result cannot be manufactured from a rejected operand. -/
theorem certified_step_poison (inst : WordCandidate P) (provider : P) (op : U8)
    (a b c : Option U64) (h : a = none ∨ b = none ∨ c = none) :
    certified_step inst provider op a b c = ok {word := none, provider} := by
  cases a <;> cases b <;> cases c <;> simp_all [certified_step]

/-- A total result contract yields an actual return, not just partial safety. -/
theorem wp_return {T : Type u} (m : Result T) (p : T → Prop) (h : m ⦃ p ⦄) :
    ∃ r, m = ok r ∧ p r := by
  cases m using Result.cases with
  | ret x => exact ⟨x,rfl,(WP.spec_ok _).mp h⟩
  | vis i k => exact False.elim ((WP.spec_vis _ _).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

/-- A deterministic operation model is just the independently validated
    candidate. Rejected/absent candidates remain absent. -/
noncomputable def modelStep (emit : P → U8 → U64 → U64 → U64 → U64)
    (provider : P) (op : U8) (a b c : Option U64) : CertifiedWord P := by
  classical
  exact ⟨match a,b,c with
    | some x,some y,some z =>
      let w := emit provider op x y z
      if certify_scalar_word op x y z w = ok true then some w else none
    | _,_,_ => none,provider⟩

theorem certified_step_model (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64)
    (h : ProviderTotal inst emit) (provider : P) (op : U8) (a b c : Option U64) :
    certified_step inst provider op a b c = ok (modelStep emit provider op a b c) := by
  classical
  cases a <;> cases b <;> cases c <;> simp only [certified_step,modelStep]
  rename_i a b c
  obtain ⟨r,he,_⟩ := wp_return _ _ (certify_scalar_word_spec op a b c (emit provider op a b c))
  cases r <;> simp [h provider op a b c, he]

noncomputable def checkedOperations (emit : P → U8 → U64 → U64 → U64 → U64) : Operations (CertifiedWord P) :=
  { add := fun a b => modelStep emit a.provider 3#u8 a.word b.word (some 0#u64)
    sub := fun a b => modelStep emit a.provider 4#u8 a.word b.word (some 0#u64)
    mul := fun a b => modelStep emit a.provider 5#u8 a.word b.word (some 0#u64)
    div := fun a b => modelStep emit a.provider 6#u8 a.word b.word (some 0#u64)
    neg := fun a => modelStep emit a.provider 0#u8 a.word (some 0#u64) (some 0#u64) }

noncomputable def checkedRoot (emit : P → U8 → U64 → U64 → U64 → U64) (a : CertifiedWord P) :=
  modelStep emit a.provider 7#u8 a.word (some 0#u64) (some 0#u64)

noncomputable def checkedFused (emit : P → U8 → U64 → U64 → U64 → U64) (a b c : CertifiedWord P) :=
  modelStep emit a.provider 8#u8 a.word b.word c.word

/-- The actual extracted arithmetic trait implementation satisfies the
    deterministic checked model. No primitive correctness premise remains. -/
theorem checked_arithmetic_refines (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64)
    (h : ProviderTotal inst emit) :
    ArithmeticRefines (CertifiedWord.Insts.Native_guardsScalarArithmetic inst) (checkedOperations emit) := by
  constructor <;> intros <;> simp only [
    CertifiedWord.Insts.Native_guardsScalarArithmetic.plus,CertifiedWord.Insts.Native_guardsScalarArithmetic.minus,
    CertifiedWord.Insts.Native_guardsScalarArithmetic.times,CertifiedWord.Insts.Native_guardsScalarArithmetic.quotient,
    CertifiedWord.Insts.Native_guardsScalarArithmetic.opposite,checkedOperations] <;> apply certified_step_model inst emit h

theorem checked_root_refines (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64)
    (h : ProviderTotal inst emit) (a : CertifiedWord P) :
    (CertifiedWord.Insts.Native_guardsRootFma inst).root a = ok (checkedRoot emit a) := by
  simp only [CertifiedWord.Insts.Native_guardsRootFma.root,checkedRoot]
  apply certified_step_model inst emit h

theorem checked_fused_refines (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64)
    (h : ProviderTotal inst emit) (a b c : CertifiedWord P) :
    (CertifiedWord.Insts.Native_guardsRootFma inst).fused a b c = ok (checkedFused emit a b c) := by
  simp only [CertifiedWord.Insts.Native_guardsRootFma.fused,checkedFused]
  apply certified_step_model inst emit h

end AxiomADResearch.NativeCertifiedWord
