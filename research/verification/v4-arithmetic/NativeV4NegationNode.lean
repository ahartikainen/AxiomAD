import V4Arithmetic
import NativeBinary64Negation
import NativeBinary64Refinement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace AxiomADResearch.NativeV4NegationNode
open Aeneas Aeneas.Std Result native_guards v4_arithmetic
open NativeNegateWord NativeBinary64Negation NativeBinary64Refinement Binary64Certificate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048

def wordDecode (w : U64) : Option ℚ := decode (fields w)
def finite (w : U64) : Prop := (wordDecode w).isSome = true
abbrev NodeResult := U64 × U64 × U64 × U64

theorem negate_word_both (w : U64) : negate_word w ⦃ r =>
    r.val = flipped w.val ∧ wordDecode r = (wordDecode w).map Neg.neg ⦄ := by
  apply WP.spec_and
  · exact negate_word_spec w
  · exact negate_word_decode w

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

theorem decode_pos_zero : wordDecode 0#u64 = some 0 :=
  signed_zero _ (by decide) (by decide)

theorem decode_neg_zero : wordDecode 9223372036854775808#u64 = some 0 :=
  signed_zero _ (by decide) (by decide)

/-- All four returned words, including the signed zero of the score tangent,
    are fixed by the input. The score is the derivative with respect to the
    operand, not yet a whole-graph input gradient. -/
def nodeBitPost (a d : Option U64) (r : Option NodeResult) : Prop :=
  match a, d, r with
  | some a, some d, none => ¬ (finite a ∧ finite d)
  | some a, some d, some (v,t,g,h) => finite a ∧ finite d ∧
      v.val = flipped a.val ∧ t.val = flipped d.val ∧
      g.val = 13830554455654793216 ∧
      h.val = (if 9223372036854775808 ≤ d.val then 9223372036854775808 else 0)
  | _, _, none => True
  | _, _, some _ => False

def nodeRatPost (a d : Option U64) (r : Option NodeResult) : Prop :=
  match a, d, r with
  | some a, some d, some (v,t,g,h) => ∃ x z : ℚ,
      wordDecode a = some x ∧ wordDecode d = some z ∧
      wordDecode v = some (-x) ∧ wordDecode t = some (-z) ∧
      wordDecode g = some (-1) ∧ wordDecode h = some 0
  | _, _, none => True
  | _, _, some _ => False

/-- Total WP of the actual local helper called by checked_special. -/
theorem negation_node_spec (a d : Option U64) :
    negation_node_words a d ⦃ r => nodeBitPost a d r ∧ nodeRatPost a d r ⦄ := by
  unfold negation_node_words
  cases a with
  | none => simp [WP.spec_ok,nodeBitPost,nodeRatPost]
  | some a =>
    cases d with
    | none => simp [WP.spec_ok,nodeBitPost,nodeRatPost]
    | some d =>
      dsimp only
      apply WP.spec_bind (finite_decode a)
      intro af ha
      split
      next hf =>
        have hfa : finite a := by simpa [finite,wordDecode,← ha] using hf
        apply WP.spec_bind (finite_decode d)
        intro df hd
        split
        next hf =>
          have hfd : finite d := by simpa [finite,wordDecode,← hd] using hf
          obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hfa
          obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hfd
          apply WP.spec_bind (negate_word_both a)
          intro v hv
          apply WP.spec_bind (negate_word_both d)
          intro t ht
          split
          next hp =>
            have hp' : 9223372036854775808 ≤ d.val := hp
            simp [WP.spec_ok,nodeBitPost,nodeRatPost,hfa,hfd,hv.1,ht.1,hp',hx,hz,hv.2,ht.2,decode_minus_one,decode_neg_zero]
          next hp =>
            have hp' : ¬ 9223372036854775808 ≤ d.val := hp
            simp [WP.spec_ok,nodeBitPost,nodeRatPost,hfa,hfd,hv.1,ht.1,hp',hx,hz,hv.2,ht.2,decode_minus_one,decode_pos_zero]
        next hn =>
          have hnf : ¬ finite d := by simpa [finite,wordDecode,← hd] using hn
          simp [WP.spec_ok,nodeBitPost,nodeRatPost,hnf]
      next hn =>
        have hnf : ¬ finite a := by simpa [finite,wordDecode,← ha] using hn
        simp [WP.spec_ok,nodeBitPost,nodeRatPost,hnf]

/-- A local classical derivative contract, independent of the bit program. -/
noncomputable def negReal (x : ℝ) : ℝ := -x

theorem negReal_hasDerivAt (x : ℝ) : HasDerivAt negReal (-1) x := by
  rw [show negReal = fun y : ℝ => (-1) * y from by funext y; simp [negReal]]
  simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (-1 : ℝ)

theorem negReal_deriv (x : ℝ) : deriv negReal x = -1 :=
  (negReal_hasDerivAt x).deriv

theorem negReal_second (x : ℝ) : deriv (deriv negReal) x = 0 := by
  rw [show deriv negReal = fun _ => -1 from funext negReal_deriv]
  exact deriv_const x _

def nodeRealPost (a d : Option U64) (r : Option NodeResult) : Prop :=
  match a, d, r with
  | some a, some d, some (v,t,g,h) => ∃ x z rv rt rg rh : ℚ,
      wordDecode a = some x ∧ wordDecode d = some z ∧
      wordDecode v = some rv ∧ wordDecode t = some rt ∧
      wordDecode g = some rg ∧ wordDecode h = some rh ∧
      (rv : ℝ) = negReal x ∧ (rt : ℝ) = deriv negReal x * z ∧
      (rg : ℝ) = deriv negReal x ∧ (rh : ℝ) = deriv (deriv negReal) x * z
  | _, _, none => True
  | _, _, some _ => False

theorem node_rat_to_real (a d : Option U64) (r : Option NodeResult)
    (hr : nodeRatPost a d r) : nodeRealPost a d r := by
  cases a <;> cases d <;> cases r <;> simp only [nodeRatPost,nodeRealPost] at hr ⊢
  rename_i a d j
  rcases j with ⟨v,t,g,h⟩
  obtain ⟨x,z,hx,hz,hv,ht,hg,hh⟩ := hr
  refine ⟨x,z,-x,-z,-1,0,hx,hz,hv,ht,hg,hh,?_,?_,?_,?_⟩
  · simp [negReal]
  · simp [negReal_deriv]
  · simp [negReal_deriv]
  · simp [negReal_second]

theorem negation_node_refinement (a d : Option U64) :
    negation_node_words a d ⦃ r => nodeBitPost a d r ∧ nodeRealPost a d r ⦄ := by
  apply WP.spec_mono (negation_node_spec a d)
  intro r hr
  exact ⟨hr.1,node_rat_to_real a d r hr.2⟩

end AxiomADResearch.NativeV4NegationNode
