import NativeV4ArithmeticProof

namespace AxiomADResearch.NativeV4NegationPull
open Aeneas Aeneas.Std Result native_guards v4_arithmetic
open NativeWideRoundedProof NativeRoundedArithmeticProof NativeNegateWord NativeV4ArithmeticProof
open NativeBinary64Refinement
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The independent wide subtraction postcondition specifies the exact
    midpoint, parity and sign relation. Filter the rounded result only after
    evaluating that relation. A missing input is always rejected. -/
def finiteSubPost (a b : Option U64) (r : Option U64) : Prop :=
  match a, b with
  | some a, some b => ∃ candidate : Option U64,
      wideAddPost a.val (flipped b.val) candidate ∧
      (candidate.isSome = true ↔ finiteInput a.val ∧ finiteInput b.val) ∧
      r = candidate.filter (fun w => (wordDecode w).isSome)
  | _, _ => r = none

theorem finite_sub_word_spec (a b : Option U64) :
    finite_sub_word a b ⦃ r => finiteSubPost a b r ⦄ := by
  unfold finite_sub_word
  cases a with
  | none => simp [WP.spec_ok,finiteSubPost]
  | some a =>
    cases b with
    | none => simp [WP.spec_ok,finiteSubPost]
    | some b =>
      dsimp only
      apply WP.spec_bind (wide_sub_total a b)
      intro candidate hc
      cases candidate with
      | none =>
        exact (WP.spec_ok _).mpr ⟨none,hc.1,hc.2,rfl⟩
      | some v =>
        dsimp only
        apply WP.spec_bind (finite_decode v)
        intro f hf
        split
        next h =>
          exact (WP.spec_ok _).mpr ⟨some v,hc.1,hc.2,by simp [Option.filter,wordDecode,←hf,h]⟩
        next h =>
          exact (WP.spec_ok _).mpr ⟨some v,hc.1,hc.2,by simp [Option.filter,wordDecode,←hf,h]⟩

theorem finite_sub_accept_finite (a b : Option U64) (r : U64)
    (h : finiteSubPost a b (some r)) : finite r := by
  cases a <;> cases b <;> simp only [finiteSubPost] at h
  all_goals try contradiction
  obtain ⟨candidate,_,_,he⟩ := h
  cases candidate with
  | none => simp at he
  | some v =>
    by_cases hv : (wordDecode v).isSome = true
    · have he' : r = v := by simpa [Option.filter,hv] using he
      simpa [finite,he'] using hv
    · have hv' : (wordDecode v).isSome = false := by cases h : (wordDecode v).isSome <;> simp_all
      simp [Option.filter,hv'] at he

/-- Independent specification of the two-coordinate pullback. Both coordinates
    must succeed; the arena is not modified on partial arithmetic success. -/
def pullPost (a d w e : Option U64) (r : Option (U64 × U64)) : Prop :=
  ∃ v t : Option U64, finiteSubPost a w v ∧ finiteSubPost d e t ∧
    r = (do let v ← v; let t ← t; pure (v,t))

/-- The actual extracted integer-checked V4 negation pullback. -/
theorem negation_pull_spec (a d w e : Option U64) :
    negation_pull_words a d w e ⦃ r => pullPost a d w e r ⦄ := by
  unfold negation_pull_words
  apply WP.spec_bind (finite_sub_word_spec a w)
  intro v hv
  cases v with
  | none =>
    -- The second coordinate need not execute after the first rejection.
    -- Totality of its independent specification supplies a reference outcome.
    have ht := finite_sub_word_spec d e
    cases he : finite_sub_word d e using Result.cases with
    | ret t =>
      rw [he] at ht
      exact (WP.spec_ok _).mpr ⟨none,t,hv,(WP.spec_ok _).mp ht,rfl⟩
    | vis i k =>
      rw [he] at ht
      exact False.elim ((WP.spec_vis _ _).mp ht)
    | div =>
      rw [he] at ht
      exact False.elim (WP.spec_div.mp ht)
  | some v =>
    dsimp only
    apply WP.spec_bind (finite_sub_word_spec d e)
    intro t ht
    cases t with
    | none => exact (WP.spec_ok _).mpr ⟨some v,none,hv,ht,rfl⟩
    | some t => exact (WP.spec_ok _).mpr ⟨some v,some t,hv,ht,rfl⟩

theorem pull_accepted_finite (a d w e : Option U64) (v t : U64)
    (h : pullPost a d w e (some (v,t))) : finite v ∧ finite t := by
  obtain ⟨v',t',hv,ht,he⟩ := h
  cases v' <;> cases t' <;> simp_all
  exact ⟨finite_sub_accept_finite _ _ _ hv,finite_sub_accept_finite _ _ _ ht⟩

/-- Error propagation across the actual local real pullback target old-w.
    The third term is the local subtraction rounding error; no independent
    assumption about the correctness of the incoming adjoints is hidden. -/
theorem pull_error_bound (old incoming exactOld exactIncoming rounded : ℝ)
    (eo ei er : ℝ)
    (ho : |old-exactOld| ≤ eo) (hi : |incoming-exactIncoming| ≤ ei)
    (hr : |rounded-(old-incoming)| ≤ er) :
    |rounded-(exactOld-exactIncoming)| ≤ er+eo+ei := by
  have h := abs_sub (old-exactOld) (incoming-exactIncoming)
  have he : rounded-(exactOld-exactIncoming) =
      (rounded-(old-incoming)) + ((old-exactOld)-(incoming-exactIncoming)) := by ring
  rw [he]
  exact le_trans (abs_add_le _ _) (by linarith)

end AxiomADResearch.NativeV4NegationPull
