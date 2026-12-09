import ExactNegation
import NativeBinary64Negation
import NativeBinary64Refinement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Total refinement of the actual public, raw binary64 word API. No
    external arithmetic provider, packet, receipt or transport premise. -/
namespace AxiomADResearch.NativeExactNegationProof
open Aeneas Aeneas.Std Result exact_negation
open Binary64Certificate NativeBinary64Negation NativeBinary64Refinement NativeNegateWord
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048

def wordDecode (w : U64) : Option ℚ := decode (fields w)
def isFinite (w : U64) : Prop := (wordDecode w).isSome = true

theorem finite_spec (w : U64) : finite w ⦃ r => r = (wordDecode w).isSome ⦄ := by
  exact NativeBinary64Refinement.finite_decode w

theorem flip_spec (w : U64) : flip w ⦃ r => r.val = flipped w.val ∧
    wordDecode r = (wordDecode w).map Neg.neg ⦄ := by
  apply WP.spec_and
  · exact NativeNegateWord.negate_word_spec w
  · exact NativeBinary64Negation.negate_word_decode w

/-- Bit-level specification, including signed zeros and exact rejection. -/
def BitPost (x d n : U64) (r : Option NegationJet) : Prop :=
  match r with
  | none => ¬ (isFinite x ∧ isFinite d)
  | some j => isFinite x ∧ isFinite d ∧
      j.value.val = (if n.val % 2 = 0 then x.val else flipped x.val) ∧
      j.tangent.val = (if n.val % 2 = 0 then d.val else flipped d.val) ∧
      j.gradient.val = (if n.val % 2 = 0 then 4607182418800017408 else 13830554455654793216) ∧
      j.hvp.val = 0

/-- Rational result specification, with all four outputs finite and exact. -/
def rationalFactor (n : Nat) : ℚ := if n % 2 = 0 then 1 else -1

def RatPost (x d n : U64) (r : Option NegationJet) : Prop :=
  match r with
  | none => ¬ (isFinite x ∧ isFinite d)
  | some j => ∃ a b : ℚ, wordDecode x = some a ∧ wordDecode d = some b ∧
      wordDecode j.value = some (rationalFactor n.val * a) ∧
      wordDecode j.tangent = some (rationalFactor n.val * b) ∧
      wordDecode j.gradient = some (rationalFactor n.val) ∧ wordDecode j.hvp = some 0

theorem decode_one : wordDecode 4607182418800017408#u64 = some 1 := by
  unfold wordDecode
  rw [positive_normal _ (by decide) (by decide) (by decide)]
  congr 1
  change (4503599627370496 + 0 : Nat) * (2 : ℚ)^1023 / 2^1075 = 1
  rw [show (1075:Nat) = 1023+52 by decide, pow_add]
  norm_num only [Nat.add_zero, Nat.cast_ofNat]

theorem decode_minus_one : wordDecode 13830554455654793216#u64 = some (-1) := by
  have h := flipped_decode ⟨4607182418800017408,by decide⟩
  change wordDecode 13830554455654793216#u64 = (wordDecode 4607182418800017408#u64).map Neg.neg at h
  rw [decode_one] at h
  exact h

theorem decode_zero : wordDecode 0#u64 = some 0 :=
  signed_zero _ (by decide) (by decide)

/-- Full extracted execution is total. Finite inputs cannot be rejected,
    and success cannot occur on a nonfinite input. No overflow or panic
    is permitted by the total WP contract. -/
theorem chain_words_spec (x d n : U64) :
    exact_negation_chain_words x d n ⦃ r => BitPost x d n r ∧ RatPost x d n r ⦄ := by
  unfold exact_negation_chain_words
  apply WP.spec_bind (finite_spec x)
  intro bx hx
  split
  next h =>
    have hxF : isFinite x := by simpa [isFinite, ← hx] using h
    apply WP.spec_bind (finite_spec d)
    intro bd hd
    split
    next h =>
      have hdF : isFinite d := by simpa [isFinite, ← hd] using h
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hxF
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hdF
      step as ⟨p,hp⟩
      have hp' : p.val = n.val % 2 := by scalar_tac
      split
      next h =>
        have hz : n.val % 2 = 0 := by simpa [h] using hp'.symm
        simp [WP.spec_ok, BitPost, RatPost, rationalFactor, hxF, hdF, hz,
          ha, hb, decode_one, decode_zero]
      next h =>
        have hz : n.val % 2 ≠ 0 := by
          intro he
          apply h
          apply UScalar.eq_of_val_eq
          simp [hp',he]
        apply WP.spec_bind (flip_spec x)
        intro fx hfx
        apply WP.spec_bind (flip_spec d)
        intro fd hfd
        simp [WP.spec_ok, BitPost, RatPost, rationalFactor, hxF, hdF, hz,
          ha, hb, hfx.1, hfd.1, hfx.2, hfd.2, decode_minus_one, decode_zero]
    next h =>
      have hn : ¬ isFinite d := by simpa [isFinite, ← hd] using h
      simp [WP.spec_ok, BitPost, RatPost, hn]
  next h =>
    have hn : ¬ isFinite x := by simpa [isFinite, ← hx] using h
    simp [WP.spec_ok, BitPost, RatPost, hn]

/-- Independent exact-real function: repeated negation, not a parity-based
    implementation. -/
noncomputable def negChain (n : Nat) (x : ℝ) : ℝ :=
  Nat.rec x (fun _ y => -y) n

def realFactor (n : Nat) : ℝ := if n % 2 = 0 then 1 else -1

theorem factor_succ (n : Nat) : realFactor (n+1) = -realFactor n := by
  unfold realFactor
  by_cases h : n % 2 = 0
  · have hn : (n+1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hn, ite_eq_left h]
  · have hn : (n+1) % 2 = 0 := by omega
    rw [ite_eq_left hn, ite_eq_right h, neg_neg]

theorem chain_value (n : Nat) (x : ℝ) : negChain n x = realFactor n * x := by
  induction n with
  | zero => simp [negChain,realFactor]
  | succ n ih =>
    change -negChain n x = realFactor (n+1) * x
    rw [ih, factor_succ, neg_mul]

theorem chain_hasDerivAt (n : Nat) (x : ℝ) : HasDerivAt (negChain n) (realFactor n) x := by
  rw [show negChain n = fun y => realFactor n * y from funext (chain_value n)]
  have h := (hasDerivAt_id x).const_mul (realFactor n)
  simpa only [id_eq, mul_one] using h

theorem chain_deriv (n : Nat) (x : ℝ) : deriv (negChain n) x = realFactor n :=
  (chain_hasDerivAt n x).deriv

theorem chain_second (n : Nat) (x : ℝ) : deriv (deriv (negChain n)) x = 0 := by
  have h : deriv (negChain n) = fun _ => realFactor n := funext (chain_deriv n)
  rw [h]
  exact deriv_const x _

theorem factor_cast (n : Nat) : (rationalFactor n : ℝ) = realFactor n := by
  unfold rationalFactor realFactor
  split <;> simp

/-- Complete numerical contract, quantified over the actual inputs and exact
    classical derivatives. The derivative in the direction is Df(x)*d;
    the Hessian-vector product is D²f(x)*d. -/
def RealPost (x d n : U64) (r : Option NegationJet) : Prop :=
  match r with
  | none => ¬ (isFinite x ∧ isFinite d)
  | some j => ∃ a b v t g h : ℚ,
      wordDecode x = some a ∧ wordDecode d = some b ∧
      wordDecode j.value = some v ∧ wordDecode j.tangent = some t ∧
      wordDecode j.gradient = some g ∧ wordDecode j.hvp = some h ∧
      (v : ℝ) = negChain n.val (a : ℝ) ∧
      (t : ℝ) = deriv (negChain n.val) (a : ℝ) * (b : ℝ) ∧
      (g : ℝ) = deriv (negChain n.val) (a : ℝ) ∧
      (h : ℝ) = deriv (deriv (negChain n.val)) (a : ℝ) * (b : ℝ)

theorem rat_to_real (x d n : U64) (r : Option NegationJet) (hr : RatPost x d n r) :
    RealPost x d n r := by
  cases r with
  | none => exact hr
  | some j =>
    obtain ⟨a,b,ha,hb,hv,ht,hg,hh⟩ := hr
    refine ⟨a,b, rationalFactor n.val*a, rationalFactor n.val*b, rationalFactor n.val, 0,
      ha,hb,hv,ht,hg,hh,?_,?_,?_,?_⟩
    · rw [Rat.cast_mul, factor_cast, chain_value]
    · rw [Rat.cast_mul, factor_cast, chain_deriv]
    · rw [factor_cast, chain_deriv]
    · simp [chain_second]

/-- Public chain API: total exact computation and bit-level correspondence,
    not merely a bound on accepted candidates. -/
theorem exact_chain_refinement (x d n : U64) :
    exact_negation_chain_words x d n ⦃ r => BitPost x d n r ∧ RealPost x d n r ⦄ := by
  apply WP.spec_mono (chain_words_spec x d n)
  intro r hr
  exact ⟨hr.1,rat_to_real x d n r hr.2⟩

/-- Public single-negation API is the specialization of the same proof. -/
theorem exact_negation_refinement (x d : U64) :
    exact_negation_words x d ⦃ r => BitPost x d 1#u64 r ∧ RealPost x d 1#u64 r ⦄ := by
  exact exact_chain_refinement x d 1#u64

end AxiomADResearch.NativeExactNegationProof
