import FiniteLogReduction

namespace AxiomADResearch.NormalizedLogMixture
open ScalarJetAlgebra ScalarJetPrimitives ScalarJetExpression BinaryCurveJets FiniteLogReduction
open BinaryRangeReduction StableRangeCertificates
open Real Filter
open scoped BigOperators Topology
set_option maxHeartbeats 600000

/-- The probability semantics are a normalized mixture of positive components.
    Raw log weights are logits, not already-normalized log probabilities. -/
noncomputable def mixtureNumerator {n : ℕ} (terms : List (Expr n × Expr n))
    (f : Fin n → ℝ → ℝ) (t : ℝ) : ℝ := expSum (mixtureTerms terms) f t
noncomputable def mixtureDenominator {n : ℕ} (terms : List (Expr n × Expr n))
    (f : Fin n → ℝ → ℝ) (t : ℝ) : ℝ := expSum (terms.map Prod.fst) f t
noncomputable def mixtureDensity {n : ℕ} (terms : List (Expr n × Expr n))
    (f : Fin n → ℝ → ℝ) (t : ℝ) : ℝ := mixtureNumerator terms f t / mixtureDenominator terms f t

theorem mixture_numerator_pos {n : ℕ} (terms : List (Expr n × Expr n))
    (f : Fin n → ℝ → ℝ) (t : ℝ) (hne : terms ≠ []) : 0 < mixtureNumerator terms f t := by
  apply exp_sum_pos
  intro h; exact hne (List.map_eq_nil_iff.mp h)

theorem mixture_denominator_pos {n : ℕ} (terms : List (Expr n × Expr n))
    (f : Fin n → ℝ → ℝ) (t : ℝ) (hne : terms ≠ []) : 0 < mixtureDenominator terms f t := by
  apply exp_sum_pos
  intro h; exact hne (List.map_eq_nil_iff.mp h)

theorem mixture_density_pos {n : ℕ} (terms : List (Expr n × Expr n))
    (f : Fin n → ℝ → ℝ) (t : ℝ) (hne : terms ≠ []) : 0 < mixtureDensity terms f t :=
  div_pos (mixture_numerator_pos terms f t hne) (mixture_denominator_pos terms f t hne)

theorem mixture_log_identity {n : ℕ} (terms : List (Expr n × Expr n))
    (f : Fin n → ℝ → ℝ) (t : ℝ) (hne : terms ≠ []) :
    Real.log (mixtureDensity terms f t) =
      Real.log (mixtureNumerator terms f t)-Real.log (mixtureDenominator terms f t) :=
  Real.log_div (mixture_numerator_pos terms f t hne).ne' (mixture_denominator_pos terms f t hne).ne'

def normalizedMixtureCertificate {n : ℕ} (terms : List (Expr n × Expr n)) (p : Budget)
    (args : Fin n → ScalarJet Bounds) : Option (ScalarJet Bounds) := do
  let a ← autoLogSum (mixtureTerms terms) p args
  let b ← autoLogSum (terms.map Prod.fst) p args
  pure (addBounds a (negBounds b))

theorem normalized_mixture_empty {n : ℕ} (p : Budget) (args : Fin n → ScalarJet Bounds) :
    normalizedMixtureCertificate [] p args = none := rfl

theorem normalized_mixture_sound {n : ℕ} (terms : List (Expr n × Expr n)) (p : Budget)
    (f : Fin n → ℝ → ℝ) (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (out : ScalarJet Bounds) (h : normalizedMixtureCertificate terms p args = some out) :
    terms ≠ [] ∧ ∃ v, IsJet (fun t => Real.log (mixtureDensity terms f t)) x v ∧ out.encloses v := by
  unfold normalizedMixtureCertificate at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb',h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at h
  subst out
  obtain ⟨hne,_,_,u,hu,heu⟩ := auto_log_sum_sound _ p f x j args hj hb a ha
  obtain ⟨_,_,_,v,hv,hev⟩ := auto_log_sum_sound _ p f x j args hj hb b hb'
  have ht : terms ≠ [] := by intro he; subst terms; exact hne rfl
  refine ⟨ht,addExact u (negExact v),?_,add_bounds_sound heu (neg_bounds_sound hev)⟩
  apply jet_congr (add_jet hu (neg_jet hv))
  exact Eventually.of_forall fun t => by simpa only [sub_eq_add_neg,mixtureNumerator,mixtureDenominator] using mixture_log_identity terms f t ht

theorem normalized_mixture_admission {n : ℕ} (terms : List (Expr n × Expr n)) (p : Budget)
    (f : Fin n → ℝ → ℝ) (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (out : ScalarJet Bounds) (h : normalizedMixtureCertificate terms p args = some out)
    (reported tol : ScalarJet ℚ) (ht : acceptJet out reported tol = true) :
    |(reported.value:ℝ)-Real.log (mixtureDensity terms f x)| ≤ (tol.value:ℝ) ∧
    |(reported.first:ℝ)-deriv (fun t => Real.log (mixtureDensity terms f t)) x| ≤ (tol.first:ℝ) ∧
    |(reported.second:ℝ)-deriv (deriv (fun t => Real.log (mixtureDensity terms f t))) x| ≤ (tol.second:ℝ) := by
  obtain ⟨_,v,hv,he⟩ := normalized_mixture_sound terms p f x j args hj hb out h
  obtain ⟨h0,h1,h2⟩ := accept_jet_sound out v reported tol he ht
  exact ⟨hv.value_eq ▸ h0,hv.first_deriv.deriv.symm ▸ h1,hv.second_deriv.deriv.symm ▸ h2⟩

/-- Shift invariance of the actual normalized log weights, for arbitrary
    finite index sets. No weights are assumed to be normalized in advance. -/
noncomputable def weightTotal {I : Type} (s : Finset I) (w : I → ℝ) : ℝ := ∑ i ∈ s, Real.exp (w i)
noncomputable def weight {I : Type} (s : Finset I) (w : I → ℝ) (i : I) : ℝ := Real.exp (w i)/weightTotal s w

theorem weight_total_pos {I : Type} (s : Finset I) (w : I → ℝ) (hs : s.Nonempty) :
    0 < weightTotal s w := Finset.sum_pos (fun _ _ => Real.exp_pos _) hs

theorem normalized_weight_pos {I : Type} (s : Finset I) (w : I → ℝ) (hs : s.Nonempty) (i : I) :
    0 < weight s w i := div_pos (Real.exp_pos _) (weight_total_pos s w hs)

theorem normalized_weights_sum {I : Type} (s : Finset I) (w : I → ℝ) (hs : s.Nonempty) :
    ∑ i ∈ s, weight s w i = 1 := by
  simp only [weight,div_eq_mul_inv,← Finset.sum_mul]
  change weightTotal s w * (weightTotal s w)⁻¹ = 1
  exact mul_inv_cancel₀ (weight_total_pos s w hs).ne'

theorem weight_total_shift {I : Type} (s : Finset I) (w : I → ℝ) (c : ℝ) :
    weightTotal s (fun i => w i+c) = weightTotal s w*Real.exp c := by
  simp [weightTotal,Real.exp_add,Finset.sum_mul]

theorem weight_shift_invariant {I : Type} (s : Finset I) (w : I → ℝ) (c : ℝ) (i : I) :
    weight s (fun j => w j+c) i = weight s w i := by
  unfold weight
  rw [weight_total_shift,Real.exp_add,mul_div_mul_right _ _ (Real.exp_ne_zero c)]

/-- A normalized mixture preserves any common pointwise lower and upper
    density bound. This verifies probability weights, not just log algebra. -/
theorem mixture_convex_bounds {I : Type} (s : Finset I) (w p : I → ℝ) (hs : s.Nonempty)
    (lo hi : ℝ) (hb : ∀ i ∈ s, lo ≤ p i ∧ p i ≤ hi) :
    lo ≤ ∑ i ∈ s, weight s w i*p i ∧ ∑ i ∈ s, weight s w i*p i ≤ hi := by
  have hn := normalized_weights_sum s w hs
  constructor
  · calc
      lo = (∑ i ∈ s,weight s w i)*lo := by rw [hn,one_mul]
      _ = ∑ i ∈ s,weight s w i*lo := by rw [Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi).1 (normalized_weight_pos s w hs i).le
  · calc
      _ ≤ ∑ i ∈ s,weight s w i*hi := Finset.sum_le_sum fun i hm => mul_le_mul_of_nonneg_left (hb i hm).2 (normalized_weight_pos s w hs i).le
      _ = (∑ i ∈ s,weight s w i)*hi := by rw [Finset.sum_mul]
      _ = hi := by rw [hn,one_mul]

end AxiomADResearch.NormalizedLogMixture
