import NativeExactExtendedProof
import NativeExactArithmeticPolicyUnique

namespace AxiomADResearch.NativeExactExtendedPolicy
open Aeneas Aeneas.Std Result native_guards exact_arithmetic NativeExactArithmeticProof
open NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique NativeExactExtendedProof
open NativeRoundedArithmeticProof NativeBinary64Rounding NativeBinary64Cells NativeNegateWord
open exact_extended_arithmetic (exact_positive_sqrt_words exact_sqrt_jet TernaryJet exact_fma_jet)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

/-- Two distinct minimizing indices cannot both be nearest-even: an odd
    index loses a tie, and if both are even an intermediate index is closer. -/
theorem nearestExtended_not_lt (x : ℝ) (k l : Nat) (hk : nearestExtended x k)
    (hl : nearestExtended x l) : ¬ k < l := by
  intro hlt
  have he : |x - (indexMagnitude k:ℝ)| = |x - (indexMagnitude l:ℝ)| :=
    le_antisymm (hk.2.2 l hl.2.1).1 (hl.2.2 k hk.2.1).1
  have hke : k % 2 = 0 := by
    by_contra hn
    have hh := (hk.2.2 l hl.2.1).2 (ne_of_gt hlt) hn
    rw [he] at hh
    exact (lt_irrefl _) hh
  have hle : l % 2 = 0 := by
    by_contra hn
    have hh := (hl.2.2 k hk.2.1).2 (ne_of_lt hlt) hn
    rw [he] at hh
    exact (lt_irrefl _) hh
  have hm : k+1 < l := by omega
  have hab : (indexMagnitude k:ℝ) < indexMagnitude (k+1) := by exact_mod_cast index_strictMono (show k < k+1 by omega)
  have hbc : (indexMagnitude (k+1):ℝ) < indexMagnitude l := by exact_mod_cast index_strictMono hm
  have hmid : 2*x = (indexMagnitude k:ℝ)+indexMagnitude l := by
    rcases abs_eq_abs.mp he with h | h <;> linarith
  have hpos : 0 < x-(indexMagnitude k:ℝ) := by linarith
  have hcloser : |x-(indexMagnitude (k+1):ℝ)| < |x-(indexMagnitude k:ℝ)| := by
    rw [abs_of_pos hpos]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hj : k+1 ≤ infinityIndex := le_trans (Nat.le_of_lt hm) hl.2.1
  exact (not_lt_of_ge ((hk.2.2 (k+1) hj).1)) hcloser

theorem nearestExtended_unique (x : ℝ) (k l : Nat) (hk : nearestExtended x k)
    (hl : nearestExtended x l) : k = l := by
  have hkl := nearestExtended_not_lt x k l hk hl
  have hlk := nearestExtended_not_lt x l k hl hk
  omega

theorem nearest_functional (x : ℝ) (negative : Bool) : Functional (nearestPost x negative) := by
  intro r s hr hs
  cases r with
  | none => exact False.elim hr
  | some a =>
    cases s with
    | none => exact False.elim hs
    | some b =>
      obtain ⟨k,hk,ha⟩ := hr
      obtain ⟨l,hl,hb⟩ := hs
      have he := nearestExtended_unique x k l hk hl
      subst l
      exact congrArg some (UScalar.eq_of_val_eq (ha.trans hb.symm))

theorem sqrt_word_functional (a : Nat) : Functional (sqrtPost a) := by
  intro r s hr hs
  obtain ⟨o,ho,hr⟩ := hr
  obtain ⟨p,hp,hs⟩ := hs
  have he := parts_functional a o p ho hp
  subst p
  cases o with
  | none => exact hr.trans hs.symm
  | some v =>
    dsimp only at hr hs
    by_cases h : v.negative = true ∧ v.coefficient.val ≠ 0
    · simp [h] at hr hs
      exact hr.trans hs.symm
    · simp only [h,ite_false] at hr hs
      exact nearest_functional _ _ r s hr hs

/-- Independent policy: the unique nearest-even root word must be positive,
    and exact multiplication of that word by itself must reproduce the input
    word. The square policy includes all existing bounded exact checks. -/
def RootPolicy (a : U64) : Option U64 → Prop :=
  RBind (sqrtPost a.val) fun v r =>
    if v.val = 0 ∨ sign ≤ v.val then r = none else
    RBind (MulPolicy v v) (fun s r => if s = a then Return v r else r = none) r

theorem root_policy_spec (a : U64) : exact_positive_sqrt_words a ⦃ r => RootPolicy a r ⦄ := by
  unfold exact_positive_sqrt_words RootPolicy
  apply WP.spec_bind (rounded_sqrt_words_spec a)
  intro o ho
  cases o with
  | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
  | some v =>
    dsimp only
    refine WP.spec_mono (P₀:=fun r => if v.val = 0 ∨ sign ≤ v.val then r = none else RBind (MulPolicy v v) (fun s r => if s = a then Return v r else r = none) r) ?_ ?_
    · split
      next h =>
        have he : v.val = 0 := by simpa using congrArg (fun w : U64 => w.val) h
        simp [WP.spec_ok,he]
      next h =>
        have hn : v.val ≠ 0 := by intro hh; apply h; apply UScalar.eq_of_val_eq; simpa using hh
        simp only [hn,false_or]
        split
        next h =>
          have hs : sign ≤ v.val := by simpa [exact_extended_arithmetic.SIGN,sign] using h
          simp [WP.spec_ok,hs]
        next h =>
          have hs : ¬ sign ≤ v.val := by simpa [exact_extended_arithmetic.SIGN,sign] using h
          simp only [hs,ite_false]
          apply WP.spec_bind (exact_mul_policy v v)
          intro o ho
          cases o with
          | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
          | some s =>
            dsimp only
            split
            next h =>
              have hne : s ≠ a := by intro he; subst s; simp at h
              exact (WP.spec_ok _).mpr ⟨some s,ho,by simp [hne]⟩
            next h =>
              have he : s = a := UScalar.eq_of_val_eq (by simpa using h)
              exact (WP.spec_ok _).mpr ⟨some s,ho,by simp [he,Return]⟩
    · intro r hr
      exact ⟨some v,ho,hr⟩

theorem root_functional (a : U64) : Functional (RootPolicy a) := by
  unfold RootPolicy
  apply rbind_functional (sqrt_word_functional a.val)
  intro v
  by_cases h : v.val = 0 ∨ sign ≤ v.val
  · simp only [h,ite_true,Functional]
    intro r s hr hs
    exact hr.trans hs.symm
  · simp only [h,ite_false]
    apply rbind_functional (mul_functional v v)
    intro w
    by_cases he : w = a
    · simp only [he,ite_true]
      exact return_functional v
    · simp only [he,ite_false,Functional]
      intro r s hr hs
      exact hr.trans hs.symm

/-- Every arithmetic intermediate is required by this independent policy,
    including the strictly positive root and the two exact denominators. -/
def SqrtJetPolicy (a da : U64) : Option UnaryJet → Prop :=
  RBind (RootPolicy a) fun v =>
  RBind (MulPolicy exact_extended_arithmetic.TWO v) fun den =>
  RBind (DivPolicy exact_extended_arithmetic.ONE den) fun g =>
  RBind (MulPolicy g da) fun t =>
  RBind (MulPolicy exact_extended_arithmetic.TWO a) fun twice =>
  RBind (DivPolicy t twice) fun h =>
  NegBind h fun nh => Return ⟨v,t,g,nh⟩

theorem sqrt_jet_policy_spec (a da : U64) : exact_sqrt_jet a da ⦃ r => SqrtJetPolicy a da r ⦄ := by
  unfold exact_sqrt_jet SqrtJetPolicy
  apply WP.spec_bind (root_policy_spec a)
  intro o_v h_v
  cases o_v with
  | none => exact (WP.spec_ok _).mpr ⟨none,h_v,rfl⟩
  | some v =>
    dsimp only
    refine WP.spec_mono (P₀:=(RBind (MulPolicy exact_extended_arithmetic.TWO v) fun den => RBind (DivPolicy exact_extended_arithmetic.ONE den) fun g => RBind (MulPolicy g da) fun t => RBind (MulPolicy exact_extended_arithmetic.TWO a) fun twice => RBind (DivPolicy t twice) fun h => NegBind h fun nh => Return (⟨v,t,g,nh⟩ : UnaryJet))) ?_ ?_
    · apply WP.spec_bind (exact_mul_policy exact_extended_arithmetic.TWO v)
      intro o_den h_den
      cases o_den with
      | none => exact (WP.spec_ok _).mpr ⟨none,h_den,rfl⟩
      | some den =>
        dsimp only
        refine WP.spec_mono (P₀:=(RBind (DivPolicy exact_extended_arithmetic.ONE den) fun g => RBind (MulPolicy g da) fun t => RBind (MulPolicy exact_extended_arithmetic.TWO a) fun twice => RBind (DivPolicy t twice) fun h => NegBind h fun nh => Return (⟨v,t,g,nh⟩ : UnaryJet))) ?_ ?_
        · apply WP.spec_bind (exact_div_policy exact_extended_arithmetic.ONE den)
          intro o_g h_g
          cases o_g with
          | none => exact (WP.spec_ok _).mpr ⟨none,h_g,rfl⟩
          | some g =>
            dsimp only
            refine WP.spec_mono (P₀:=(RBind (MulPolicy g da) fun t => RBind (MulPolicy exact_extended_arithmetic.TWO a) fun twice => RBind (DivPolicy t twice) fun h => NegBind h fun nh => Return (⟨v,t,g,nh⟩ : UnaryJet))) ?_ ?_
            · apply WP.spec_bind (exact_mul_policy g da)
              intro o_t h_t
              cases o_t with
              | none => exact (WP.spec_ok _).mpr ⟨none,h_t,rfl⟩
              | some t =>
                dsimp only
                refine WP.spec_mono (P₀:=(RBind (MulPolicy exact_extended_arithmetic.TWO a) fun twice => RBind (DivPolicy t twice) fun h => NegBind h fun nh => Return (⟨v,t,g,nh⟩ : UnaryJet))) ?_ ?_
                · apply WP.spec_bind (exact_mul_policy exact_extended_arithmetic.TWO a)
                  intro o_twice h_twice
                  cases o_twice with
                  | none => exact (WP.spec_ok _).mpr ⟨none,h_twice,rfl⟩
                  | some twice =>
                    dsimp only
                    refine WP.spec_mono (P₀:=(RBind (DivPolicy t twice) fun h => NegBind h fun nh => Return (⟨v,t,g,nh⟩ : UnaryJet))) ?_ ?_
                    · apply WP.spec_bind (exact_div_policy t twice)
                      intro o_h h_h
                      cases o_h with
                      | none => exact (WP.spec_ok _).mpr ⟨none,h_h,rfl⟩
                      | some h =>
                        dsimp only
                        refine WP.spec_mono (P₀:=(NegBind h fun nh => Return (⟨v,t,g,nh⟩ : UnaryJet))) ?_ ?_
                        · apply WP.spec_bind (negate_word_spec h)
                          intro nh hnh
                          exact (WP.spec_ok _).mpr ⟨nh,hnh,rfl⟩
                        · intro r hr
                          exact ⟨some h,h_h,hr⟩
                    · intro r hr
                      exact ⟨some twice,h_twice,hr⟩
                · intro r hr
                  exact ⟨some t,h_t,hr⟩
            · intro r hr
              exact ⟨some g,h_g,hr⟩
        · intro r hr
          exact ⟨some den,h_den,hr⟩
    · intro r hr
      exact ⟨some v,h_v,hr⟩

theorem sqrt_jet_functional (a da : U64) : Functional (SqrtJetPolicy a da) := by
  unfold SqrtJetPolicy
  apply rbind_functional (root_functional a)
  intro v
  apply rbind_functional (mul_functional exact_extended_arithmetic.TWO v)
  intro den
  apply rbind_functional (div_functional exact_extended_arithmetic.ONE den)
  intro g
  apply rbind_functional (mul_functional g da)
  intro t
  apply rbind_functional (mul_functional exact_extended_arithmetic.TWO a)
  intro twice
  apply rbind_functional (div_functional t twice)
  intro h
  apply negbind_functional h
  intro nh
  exact return_functional _

def FmaJetPolicy (a b c da db dc : U64) : Option TernaryJet → Prop :=
  RBind (MulJetPolicy a b da db) fun p =>
  RBind (AddPolicy p.value c) fun v =>
  RBind (AddPolicy p.tangent dc) fun t =>
  Return ⟨v,t,p.gradient_a,p.gradient_b,exact_extended_arithmetic.ONE,p.hvp_a,p.hvp_b,0#u64⟩

theorem fma_jet_policy_spec (a b c da db dc : U64) : exact_fma_jet a b c da db dc ⦃ r => FmaJetPolicy a b c da db dc r ⦄ := by
  unfold exact_fma_jet FmaJetPolicy
  apply WP.spec_bind (mul_policy_spec a b da db)
  intro o_p h_p
  cases o_p with
  | none => exact (WP.spec_ok _).mpr ⟨none,h_p,rfl⟩
  | some p =>
    dsimp only
    refine WP.spec_mono (P₀:=(RBind (AddPolicy p.value c) fun v => RBind (AddPolicy p.tangent dc) fun t => Return (⟨v,t,p.gradient_a,p.gradient_b,exact_extended_arithmetic.ONE,p.hvp_a,p.hvp_b,0#u64⟩ : TernaryJet))) ?_ ?_
    · apply WP.spec_bind (exact_add_policy p.value c)
      intro o_v h_v
      cases o_v with
      | none => exact (WP.spec_ok _).mpr ⟨none,h_v,rfl⟩
      | some v =>
        dsimp only
        refine WP.spec_mono (P₀:=(RBind (AddPolicy p.tangent dc) fun t => Return (⟨v,t,p.gradient_a,p.gradient_b,exact_extended_arithmetic.ONE,p.hvp_a,p.hvp_b,0#u64⟩ : TernaryJet))) ?_ ?_
        · apply WP.spec_bind (exact_add_policy p.tangent dc)
          intro o_t h_t
          cases o_t with
          | none => exact (WP.spec_ok _).mpr ⟨none,h_t,rfl⟩
          | some t =>
            dsimp only
            refine WP.spec_mono (P₀:=(Return (⟨v,t,p.gradient_a,p.gradient_b,exact_extended_arithmetic.ONE,p.hvp_a,p.hvp_b,0#u64⟩ : TernaryJet))) ?_ ?_
            · exact (WP.spec_ok _).mpr rfl
            · intro r hr
              exact ⟨some t,h_t,hr⟩
        · intro r hr
          exact ⟨some v,h_v,hr⟩
    · intro r hr
      exact ⟨some p,h_p,hr⟩

theorem fma_jet_functional (a b c da db dc : U64) : Functional (FmaJetPolicy a b c da db dc) := by
  unfold FmaJetPolicy
  apply rbind_functional (mul_jet_functional a b da db)
  intro p
  apply rbind_functional (add_functional p.value c)
  intro v
  apply rbind_functional (add_functional p.tangent dc)
  intro t
  exact return_functional _

theorem root_complete_refinement (a : U64) :
    CompletePolicyRefinement (exact_positive_sqrt_words a) (RootPolicy a) (PositiveRootPost a) :=
  complete_policy_refinement (WP.spec_and (root_policy_spec a) (exact_positive_sqrt_spec a)) (root_functional a)

theorem sqrt_complete_refinement (a da : U64) :
    CompletePolicyRefinement (exact_sqrt_jet a da) (SqrtJetPolicy a da) (SqrtRealPost a da) :=
  complete_policy_refinement (WP.spec_and (sqrt_jet_policy_spec a da) (exact_sqrt_refinement a da)) (sqrt_jet_functional a da)

theorem fma_complete_refinement (a b c da db dc : U64) :
    CompletePolicyRefinement (exact_fma_jet a b c da db dc) (FmaJetPolicy a b c da db dc) (FmaRealPost a b c da db dc) :=
  complete_policy_refinement (WP.spec_and (fma_jet_policy_spec a b c da db dc) (exact_fma_refinement a b c da db dc)) (fma_jet_functional a b c da db dc)

end AxiomADResearch.NativeExactExtendedPolicy
