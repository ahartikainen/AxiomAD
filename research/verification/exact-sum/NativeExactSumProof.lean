import ExactSum
import NativeExactArithmeticPolicyUnique
import NativeExactSumCalculus

namespace AxiomADResearch.NativeExactSumProof
open Aeneas Aeneas.Std Result ControlFlow native_guards exact_arithmetic exact_sum
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeBinary64Refinement NativeBinary64Scale NativeBinary64Cells NativeBinary64Arithmetic NativeBinary64Rounding NativeNegateWord NativeBinary64Negation
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

abbrev Words := Slice U64

/-- Independent policy for the first k words. Each prefix follows the
    established exact-add policy; rejection is absorbing. -/
noncomputable def prefixPolicy (words : Words) : Nat → Option U64 → Prop
  | 0 => Return 0#u64
  | k+1 => RBind (prefixPolicy words k) (fun acc => AddPolicy acc words.val[k]!)

theorem prefix_functional (words : Words) (k : Nat) : Functional (prefixPolicy words k) := by
  induction k with
  | zero => exact return_functional _
  | succ k ih => exact rbind_functional ih (fun acc => add_functional acc _)

theorem prefix_failure_extend (words : Words) (k l : Nat) (h : k ≤ l)
    (hp : prefixPolicy words k none) : prefixPolicy words l none := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using hp
  | succ d ih =>
    change RBind (prefixPolicy words (k+d)) (fun acc => AddPolicy acc words.val[k+d]!) none
    exact ⟨none,ih (by omega),rfl⟩

/-- The actual extracted loop terminates, preserves its prefix invariant,
    and returns precisely the independent policy result (including failure). -/
theorem sum_words_policy (words : Words) : exact_sum_words words ⦃ r => prefixPolicy words words.length r ⦄ := by
  unfold exact_sum_words exact_sum_words_loop
  apply loop.spec_decr_nat (fun p : Usize × U64 => words.length-p.1.val)
    (fun p => p.1.val ≤ words.length ∧ prefixPolicy words p.1.val (some p.2))
    _ _ _ ?_ ?_
  · rintro ⟨i,acc⟩ hi
    dsimp only at hi ⊢
    unfold exact_sum_words_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < words.length := h
      apply WP.spec_bind (Slice.index_usize_spec words i hb)
      intro w hw
      have he : words.val[i.val]! = w := by rw [getElem!_pos words.val i.val hb,hw]
      apply WP.spec_bind (exact_add_policy acc w)
      intro r hr
      rw [← he] at hr
      cases r with
      | none =>
        apply (WP.spec_ok _).mpr
        exact prefix_failure_extend words (i.val+1) words.length (by omega) ⟨some acc,hi.2,hr⟩
      | some z =>
        have hm : i.val+(1#usize).val ≤ Usize.max := by have := words.property; scalar_tac
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) hm)
        intro j hj
        have hj' : j.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [hj']
        exact ⟨some acc,hi.2,hr⟩
    next h =>
      have hn : words.length ≤ i.val := by scalar_tac
      have he : i.val=words.length := by omega
      apply (WP.spec_ok _).mpr
      simpa only [← he] using hi.2
  · exact ⟨by simp, rfl⟩

/-- Rational sum, independently of native rounding and admission. -/
noncomputable def decodedPrefix (words : Words) : Nat → ℚ
  | 0 => 0
  | k+1 => decodedPrefix words k + (wordDecode words.val[k]!).getD 0

/-- A successful prefix implies finite input words and exactly the rational sum. -/
theorem prefix_value (words : Words) (k : Nat) (z : U64)
    (hp : prefixPolicy words k (some z)) :
    (∀ i < k, ∃ q, wordDecode words.val[i]! = some q) ∧
    wordDecode z = some (decodedPrefix words k) := by
  induction k generalizing z with
  | zero =>
    have hz : z = 0#u64 := Option.some.inj hp
    subst z
    exact ⟨by simp,decode_zero⟩
  | succ k ih =>
    obtain ⟨o,ho,hr⟩ := hp
    cases o with
    | none => contradiction
    | some acc =>
      obtain ⟨hf,ha⟩ := ih acc ho
      have hpost := (add_primitive_complete acc words.val[k]!).2.2.2 _ hr
      obtain ⟨x,y,hx,hy,_,hz⟩ := hpost z rfl
      rw [ha] at hx
      have hxe : x = decodedPrefix words k := (Option.some.inj hx).symm
      subst x
      refine ⟨?_,?_⟩
      · intro i hi
        by_cases he : i=k
        · subst i; exact ⟨y,hy⟩
        · exact hf i (by omega)
      · simpa only [decodedPrefix,hy,Option.getD_some] using hz

def sumPost (words : Words) (r : Option U64) : Prop :=
  ∀ z, r=some z → (∀ i < words.length, ∃ q, wordDecode words.val[i]! = some q) ∧
    wordDecode z=some (decodedPrefix words words.length)

/-- Total functional refinement: not just success soundness, but exact
    success/rejection correspondence with the independent prefix policy. -/
theorem sum_words_complete (words : Words) :
    CompletePolicyRefinement (exact_sum_words words) (prefixPolicy words words.length) (sumPost words) := by
  apply complete_policy_refinement _ (prefix_functional words words.length)
  apply WP.spec_mono (sum_words_policy words)
  intro r hr
  refine ⟨hr,?_⟩
  intro z hz
  subst r
  exact prefix_value words words.length z hr

/-- The finite rational sum does not depend on the evaluation implementation. -/
theorem decodedPrefix_sum (words : Words) (k : Nat) :
    decodedPrefix words k = ∑ i : Fin k, (wordDecode words.val[i.val]!).getD 0 := by
  induction k with
  | zero => simp [decodedPrefix]
  | succ k ih =>
    rw [decodedPrefix,Fin.sum_univ_castSucc,ih]
    rfl

noncomputable def decodedReal (words : Words) (k : Nat) : Fin k → ℝ :=
  fun i => ((wordDecode words.val[i.val]!).getD 0 : ℚ)

theorem decoded_real_sum (words : Words) (k : Nat) :
    (decodedPrefix words k : ℝ) = NativeExactSumCalculus.model (decodedReal words k) := by
  rw [decodedPrefix_sum]
  simp [NativeExactSumCalculus.model,decodedReal]

/-- Independent policy for the whole raw-word AD request. -/
def jetPolicy (values directions : Words) (r : Option SumJet) : Prop :=
  if values.length = directions.length then
    RBind (prefixPolicy values values.length) (fun v =>
      RBind (prefixPolicy directions directions.length) (fun d =>
        Return ⟨v,d,Slice.len values⟩)) r
  else r = none

theorem jet_functional (values directions : Words) : Functional (jetPolicy values directions) := by
  unfold jetPolicy
  split
  · apply rbind_functional (prefix_functional values values.length)
    intro v
    apply rbind_functional (prefix_functional directions directions.length)
    intro d
    exact return_functional _
  · intro r s hr hs
    exact hr.trans hs.symm

theorem sum_jet_policy (values directions : Words) :
    exact_sum_jet values directions ⦃ r => jetPolicy values directions r ⦄ := by
  unfold exact_sum_jet
  dsimp only
  split
  next h =>
    have hn : values.length ≠ directions.length := by scalar_tac
    simp [WP.spec_ok,jetPolicy,hn]
  next h =>
    have he : values.length = directions.length := by scalar_tac
    simp only [jetPolicy, ite_eq_left he]
    apply WP.spec_bind (sum_words_policy values)
    intro o ho
    cases o with
    | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
    | some v =>
      refine WP.spec_mono (P₀ := RBind (prefixPolicy directions directions.length) (fun d => Return (⟨v,d,Slice.len values⟩ : SumJet))) ?_ ?_
      · apply WP.spec_bind (sum_words_policy directions)
        intro o' ho'
        cases o' with
        | none => exact (WP.spec_ok _).mpr ⟨none,ho',rfl⟩
        | some d => exact (WP.spec_ok _).mpr ⟨some d,ho',rfl⟩
      · intro r hr
        exact ⟨some v,ho,hr⟩

theorem gradient_word_spec (r : SumJet) (i : Usize) :
    SumJet.gradient_word r i ⦃ w => w = if i.val < r.input_count.val then some ONE else none ⦄ := by
  unfold SumJet.gradient_word
  split
  next h => have hn : i.val < r.input_count.val := h; simp [WP.spec_ok,hn,ONE]
  next h => have hn : ¬ i.val < r.input_count.val := h; simp [WP.spec_ok,hn]

theorem hvp_word_spec (r : SumJet) (i : Usize) :
    SumJet.hvp_word r i ⦃ w => w = if i.val < r.input_count.val then some 0#u64 else none ⦄ := by
  unfold SumJet.hvp_word
  split
  next h => have hn : i.val < r.input_count.val := h; simp [WP.spec_ok,hn]
  next h => have hn : ¬ i.val < r.input_count.val := h; simp [WP.spec_ok,hn]

/-- Every successful native result agrees with the independent real sum and
    its classical directional derivative, gradient and HVP. -/
def jetPost (values directions : Words) (r : Option SumJet) : Prop :=
  ∀ j, r=some j → values.length = directions.length ∧
    j.input_count.val = values.length ∧
    (∀ i < values.length, ∃ q, wordDecode values.val[i]! = some q) ∧
    (∀ i < directions.length, ∃ q, wordDecode directions.val[i]! = some q) ∧
    wordDecode j.value = some (decodedPrefix values values.length) ∧
    wordDecode j.tangent = some (decodedPrefix directions directions.length) ∧
    (decodedPrefix values values.length : ℝ) = NativeExactSumCalculus.model (decodedReal values values.length) ∧
    HasDerivAt (fun t : ℝ => NativeExactSumCalculus.model
      (fun i => decodedReal values values.length i + t * decodedReal directions values.length i))
      (decodedPrefix directions directions.length : ℝ) 0 ∧
    (∀ i : Usize, SumJet.gradient_word j i ⦃ w =>
      if hi : i.val < values.length then ∃ u q, w=some u ∧ wordDecode u=some q ∧
        HasDerivAt (fun t : ℝ => NativeExactSumCalculus.model
          (fun k => decodedReal values values.length k + t*(if k=(⟨i.val,hi⟩ : Fin values.length) then 1 else 0))) (q:ℝ) 0
      else w=none ⦄) ∧
    (∀ i : Usize, SumJet.hvp_word j i ⦃ w =>
      if hi : i.val < values.length then ∃ u q, w=some u ∧ wordDecode u=some q ∧
        HasDerivAt (fun t : ℝ => NativeExactSumCalculus.gradient
          (fun k => decodedReal values values.length k + t*decodedReal directions values.length k)
          (⟨i.val,hi⟩ : Fin values.length)) (q:ℝ) 0
      else w=none ⦄)

theorem jet_policy_value (values directions : Words) (r : Option SumJet) (hp : jetPolicy values directions r) :
    jetPost values directions r := by
  intro j hj
  subst r
  unfold jetPolicy at hp
  split at hp
  next h =>
    obtain ⟨o,ho,hr⟩ := hp
    cases o with
    | none => contradiction
    | some v =>
      obtain ⟨o',ho',hr'⟩ := hr
      cases o' with
      | none => contradiction
      | some d =>
        have hj' : j = ⟨v,d,Slice.len values⟩ := Option.some.inj hr'
        subst j
        obtain ⟨hf,hv⟩ := prefix_value values values.length v ho
        obtain ⟨hd,ht⟩ := prefix_value directions directions.length d ho'
        refine ⟨h,by simp,hf,hd,hv,ht,decoded_real_sum values values.length,?_,?_,?_⟩
        · have hs : (decodedPrefix directions directions.length : ℝ) = NativeExactSumCalculus.model (decodedReal directions values.length) := by
            rw [← h, decoded_real_sum]
          rw [hs]
          exact NativeExactSumCalculus.model_jvp (decodedReal values values.length) (decodedReal directions values.length) 0
        · intro i
          apply WP.spec_mono (gradient_word_spec ⟨v,d,Slice.len values⟩ i)
          intro w hw
          have he : (Slice.len values).val = values.length := by simp
          dsimp only at hw
          rw [he] at hw
          by_cases hi : i.val < values.length
          · simp only [hi,dite_eq_left,ite_eq_left] at hw ⊢
            refine ⟨ONE,1,hw,decode_one,?_⟩
            simpa [NativeExactSumCalculus.gradient] using NativeExactSumCalculus.model_partial
              (decodedReal values values.length) (⟨i.val,hi⟩ : Fin values.length)
          · simpa [hi] using hw
        · intro i
          apply WP.spec_mono (hvp_word_spec ⟨v,d,Slice.len values⟩ i)
          intro w hw
          have he : (Slice.len values).val = values.length := by simp
          dsimp only at hw
          rw [he] at hw
          by_cases hi : i.val < values.length
          · simp only [hi,dite_eq_left,ite_eq_left] at hw ⊢
            refine ⟨0#u64,0,hw,decode_zero,?_⟩
            simpa [NativeExactSumCalculus.hvp] using NativeExactSumCalculus.model_hvp
              (decodedReal values values.length) (decodedReal directions values.length)
              (⟨i.val,hi⟩ : Fin values.length) 0
          · simpa [hi] using hw
  next h => contradiction

/-- Complete raw API refinement: unique admission including rejection,
    exact primal/JVP and all coordinate getters in the admitted policy. -/
theorem sum_jet_complete (values directions : Words) :
    CompletePolicyRefinement (exact_sum_jet values directions) (jetPolicy values directions) (jetPost values directions) := by
  apply complete_policy_refinement _ (jet_functional values directions)
  apply WP.spec_mono (sum_jet_policy values directions)
  intro r hr
  exact ⟨hr,jet_policy_value values directions r hr⟩

end AxiomADResearch.NativeExactSumProof
