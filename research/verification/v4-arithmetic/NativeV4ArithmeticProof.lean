import V4Arithmetic
import NativeWideRoundedProof
import NativeBinary64Negation
import NativeBinary64Refinement
import Mathlib.Analysis.Calculus.Deriv.Add

namespace AxiomADResearch.NativeV4ArithmeticProof
open Aeneas Aeneas.Std Result native_guards v4_arithmetic
open NativeWideRoundedProof NativeRoundedArithmeticProof NativeNegateWord
open NativeBinary64Negation NativeBinary64Refinement Binary64Certificate
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

def wordDecode (w : U64) : Option ℚ := decode (fields w)
def finite (w : U64) : Prop := (wordDecode w).isSome = true

def negPost (a : U64) (r : Option U64) : Prop :=
  match r with
  | none => ¬ finite a
  | some v => finite a ∧ v.val = flipped a.val ∧ wordDecode v = (wordDecode a).map Neg.neg

theorem negate_word_both (w : U64) : negate_word w ⦃ r =>
    r.val = flipped w.val ∧ wordDecode r = (wordDecode w).map Neg.neg ⦄ := by
  apply WP.spec_and
  · exact negate_word_spec w
  · exact negate_word_decode w

/-- The actual integer candidate dispatch has no assumed candidate provider.
    Tags are the CheckedScalarOp ABI (not the graph wire operation tags). -/
def dispatchPost (op : Nat) (a b c : U64) (r : Option U64) : Prop :=
  match op with
  | 0 => negPost a r
  | 1 => mulPost a.val a.val r
  | 2 => divPost 4607182418800017408 a.val r
  | 3 => wideAddPost a.val b.val r ∧ (r.isSome = true ↔ finiteInput a.val ∧ finiteInput b.val)
  | 4 => wideAddPost a.val (flipped b.val) r ∧ (r.isSome = true ↔ finiteInput a.val ∧ finiteInput b.val)
  | 5 => mulPost a.val b.val r
  | 6 => divPost a.val b.val r
  | 7 => sqrtPost a.val r
  | 8 => wideFmaPost a.val b.val c.val r ∧ (r.isSome = true ↔ finiteInput a.val ∧ finiteInput b.val ∧ finiteInput c.val)
  | _ => r = none

theorem integer_candidate_spec (op : U8) (a b c : U64) :
    integer_candidate_words op a b c ⦃ r => dispatchPost op.val a b c r ⦄ := by
  unfold integer_candidate_words
  split
  next =>
    change (do let b ← finite_word a; if b then do let i ← negate_word a; ok (some i) else ok none) ⦃ r => negPost a r ⦄
    apply WP.spec_bind (finite_decode a)
    intro f hf
    split
    next h =>
      apply WP.spec_bind (negate_word_both a)
      intro r hr
      apply (WP.spec_ok _).mpr
      exact ⟨by simpa [finite,wordDecode,←hf] using h,hr.1,hr.2⟩
    next h => simp [WP.spec_ok,negPost,finite,wordDecode,←hf,h]
  next => exact rounded_mul_words_spec a a
  next => exact rounded_div_words_spec 4607182418800017408#u64 a
  next => exact wide_add_total a b
  next => exact wide_sub_total a b
  next => exact rounded_mul_words_spec a b
  next => exact rounded_div_words_spec a b
  next => exact rounded_sqrt_words_spec a
  next => exact wide_fma_total a b c
  next h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    have hb : 8 < op.val := by
      by_contra hn
      have he : op.val = 0 ∨ op.val = 1 ∨ op.val = 2 ∨ op.val = 3 ∨ op.val = 4 ∨
        op.val = 5 ∨ op.val = 6 ∨ op.val = 7 ∨ op.val = 8 := by omega
      rcases he with h|h|h|h|h|h|h|h|h
      · exact h0 (UScalar.eq_of_val_eq h)
      · exact h1 (UScalar.eq_of_val_eq h)
      · exact h2 (UScalar.eq_of_val_eq h)
      · exact h3 (UScalar.eq_of_val_eq h)
      · exact h4 (UScalar.eq_of_val_eq h)
      · exact h5 (UScalar.eq_of_val_eq h)
      · exact h6 (UScalar.eq_of_val_eq h)
      · exact h7 (UScalar.eq_of_val_eq h)
      · exact h8 (UScalar.eq_of_val_eq h)
    obtain ⟨k,hk⟩ : ∃ k : Nat, op.val = k+9 := ⟨op.val-9,by omega⟩
    rw [hk]
    exact (WP.spec_ok _).mpr rfl

end AxiomADResearch.NativeV4ArithmeticProof
