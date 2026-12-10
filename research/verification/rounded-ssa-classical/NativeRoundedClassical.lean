import NativeRoundedClassicalReverse

/-! Classical derivative and explicit absolute-error contract for the public
    rounded SSA executor. Only successful results are certified; the domain
    proof and differentiation are independent of native acceptance choices. -/
namespace AxiomADResearch.NativeRoundedClassical
open Aeneas Aeneas.Std Result native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open NativeRoundedClassicalLocal NativeRoundedClassicalForward NativeRoundedClassicalReverse
open NativeRoundedNumericalBounds (realValue encloses nominal_enclosed)
open exact_ssa_extended (Instruction)
open Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem value_agree (n : Instruction) (f g : Curves) (s u : ℝ)
    (h : ∀ i ∈ indices n, f i s=g i u) : value n f s=value n g u := by
  cases n <;> simp_all [indices,value]

theorem domain_agree (n : Instruction) (f g : Curves) (s u : ℝ)
    (h : ∀ i ∈ indices n, f i s=g i u) : curveDomain n f s ↔ curveDomain n g u := by
  cases n <;> simp_all [indices,curveDomain]

theorem tangent_agree (n : Instruction) (f g : Curves) (d : Nat→ℝ) (s u : ℝ)
    (h : ∀ i ∈ indices n, f i s=g i u) : tangent n f d s=tangent n g d u := by
  cases n <;> simp_all [indices,tangent,coefficients]

theorem trace_agree (base alt : Curves) (inputs : Nat) (c : Code) (n : Nat) (s u : ℝ)
    (hb : ∀ i < inputs, base i s=alt i u) (hc : curveOK base inputs c n s) :
    ∀ i < inputs+n, (curveForward base inputs c n).1 i s=(curveForward alt inputs c n).1 i u := by
  induction n with
  | zero => intro i hi; exact hb i (by simpa using hi)
  | succ n ih =>
    have hp : curveOK base inputs c n s := fun j hj => hc j (by omega)
    intro i hi
    by_cases h : i < inputs+n
    · rw [(curve_prefix base inputs c n (n+1) (by omega)).1 i h,
          (curve_prefix alt inputs c n (n+1) (by omega)).1 i h]
      exact ih hp i h
    · have he : i=inputs+n := by omega
      subst i
      rw [(curve_instruction base inputs c (n+1) n (by omega)).1,
          (curve_instruction alt inputs c (n+1) n (by omega)).1]
      exact value_agree _ _ _ _ _ (fun j hj => ih hp j ((hc n (by omega)).1 j hj))

theorem trace_ok_agree (base alt : Curves) (inputs : Nat) (c : Code) (n : Nat) (s u : ℝ)
    (hb : ∀ i < inputs, base i s=alt i u) (hc : curveOK base inputs c n s) :
    curveOK alt inputs c n u := by
  intro j hj
  have h := hc j hj
  exact ⟨h.1,(domain_agree _ _ _ s u (fun i hi => trace_agree base alt inputs c j s u hb
    (fun k hk => hc k (by omega)) i (h.1 i hi))).mp h.2⟩

theorem trace_tangent (base alt : Curves) (inputs : Nat) (c : Code) (n j : Nat) (s u : ℝ)
    (hj : j < n) (hb : ∀ i < inputs, base i s=alt i u) (hc : curveOK base inputs c n s)
    (hf : ∀ i < inputs, DifferentiableAt ℝ (alt i) u) :
    let d := fun i => deriv ((curveForward alt inputs c n).1 i) u
    d (inputs+j)=(((curveForward base inputs c n).2 j).map (fun e => e.2 s*d e.1)).sum := by
  dsimp only
  have ha := trace_ok_agree base alt inputs c n s u hb hc
  have h := ha j hj
  rw [(curve_instruction alt inputs c n j hj).1,(curve_instruction base inputs c n j hj).2]
  have hd : ∀ i ∈ indices (codeAt c j), HasDerivAt ((curveForward alt inputs c j).1 i)
      (deriv ((curveForward alt inputs c n).1 i) u) u := by
    intro i hi
    rw [(curve_prefix alt inputs c j n (by omega)).1 i (h.1 i hi)]
    exact (curve_differentiable alt inputs c j u hf (fun k hk => ha k (by omega)) i (h.1 i hi)).hasDerivAt
  rw [(local_chain _ _ _ _ h.2 hd).deriv]
  exact tangent_agree _ _ _ _ u s (fun i hi => (trace_agree base alt inputs c j s u hb
    (fun k hk => hc k (by omega)) i ((hc j hj).1 i hi)).symm)

/-- The objective is independently evaluated under a coordinate perturbation.
    No AD recurrence occurs in the definition of its partial derivative. -/
noncomputable def perturb (x : Inputs) (j : Nat) (s : ℝ) : Curves :=
  fun i u => inputCurve x i s + if i=j then u else 0

noncomputable def partialCurve (x : Inputs) (c : Code) (j : Nat) : Curve :=
  fun s => deriv ((curveForward (perturb x j s) x.length c c.length).1 (x.length+c.length-1)) 0

noncomputable def primalCurves (x : Inputs) (c : Code) : Curves :=
  (curveForward (inputCurve x) x.length c c.length).1

noncomputable def adjointCurves (x : Inputs) (c : Code) : Curves :=
  reverseCurves x.length c.length (curveForward (inputCurve x) x.length c c.length).2
    (initialCurves (x.length+c.length)) c.length

theorem classical_partial (x : Inputs) (c : Code) (j : Nat) (s : ℝ) (hj : j < x.length)
    (hn : 0 < x.length+c.length) (hc : curveOK (inputCurve x) x.length c c.length s) :
    adjointCurves x c j s = partialCurve x c j s := by
  let base := inputCurve x
  let alt := perturb x j s
  let d : Nat→ℝ := fun i => deriv ((curveForward alt x.length c c.length).1 i) 0
  let es := (curveForward base x.length c c.length).2
  have hb : ∀ i < x.length, base i s=alt i 0 := by
    intro i hi
    simp [base,alt,perturb]
  have hf : ∀ i < x.length, DifferentiableAt ℝ (alt i) 0 := by
    intro i hi
    change DifferentiableAt ℝ (fun u : ℝ => inputCurve x i s + if i=j then u else 0) 0
    by_cases h : i=j <;> simp only [h,ite_true,ite_false] <;> fun_prop
  have hchron : ∀ k < c.length, ∀ e ∈ es k, e.1 < x.length+k := by
    intro k hk e he
    rw [show es k=(coefficients (codeAt c k) (curveForward base x.length c k).1) from
        (curve_instruction base x.length c c.length k hk).2] at he
    apply (hc k hk).1
    change e.1 ∈ targets (codeAt c k)
    rw [←coefficient_targets (codeAt c k) (curveForward base x.length c k).1]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have htan : ∀ k < c.length, d (x.length+k)=((es k).map (fun e => e.2 s*d e.1)).sum :=
    fun k hk => trace_tangent base alt x.length c c.length k s 0 hk hb hc hf
  have hinit : ∀ i < x.length, d i=if i=j then 1 else 0 := by
    intro i hi
    dsimp only [d]
    rw [curve_input alt x.length c c.length i hi]
    change deriv (fun u : ℝ => inputCurve x i s + if i=j then u else 0) 0 = _
    by_cases h : i=j <;> simp [h]
  have hp := sweep_pairing x.length c.length es d s c.length hn (Nat.le_refl _) hchron htan
  rw [Nat.sub_self,Nat.add_zero,basis_pairing _ _ _ _ _ hj hinit] at hp
  exact hp

/-- The gradient is the coordinate partial derivative of the independently
    evaluated objective; its derivative along the input direction is the HVP. -/
theorem accepted_reverse_jets (x : Inputs) (c : Code) (hn : 0 < x.length+c.length)
    (hv : visited x c c.length) :
    ∀ j < x.length, DifferentiableAt ℝ (partialCurve x c j) 0 ∧
      jet (partialCurve x c j) 0 = reversePrefix x.length c.length (forwardRef x c c.length).2
        (initialRef (x.length+c.length)) c.length j := by
  obtain ⟨hok,ht,he⟩ := accepted_forward_jets x c c.length hv
  have hnear := graph_domain_near (inputCurve x) x.length c c.length 0
    (fun i _ => (input_jet x i).1) hok
  have hjets := reverse_jets x.length c.length (curveForward (inputCurve x) x.length c c.length).2
    (forwardRef x c c.length).2 0 c.length (Nat.le_refl _) (fun j hj =>
      ⟨he j hj,curve_coeff_differentiable _ _ _ _ _ _ (fun i _ => (input_jet x i).1) hok hj⟩)
  intro j hj
  have hEq : adjointCurves x c j =ᶠ[𝓝 (0:ℝ)] partialCurve x c j := by
    filter_upwards [hnear] with s hs
    exact classical_partial x c j s hj hn hs
  have hd : HasDerivAt (partialCurve x c j) (deriv (adjointCurves x c j) 0) 0 :=
    (hjets j).1.hasDerivAt.congr_of_eventuallyEq hEq.symm
  refine ⟨hd.differentiableAt,?_⟩
  calc
    jet (partialCurve x c j) 0 = jet (adjointCurves x c j) 0 := by
      unfold jet
      rw [hd.deriv,hEq.symm.self_of_nhds]
    _ = _ := (hjets j).2

/-- Exact real error radius computed from the decoded output words. This is
    not a potentially under-rounded floating-point subtraction. -/
noncomputable def radius (b : Bounded) : ℝ :=
  max (realValue b.estimate.bv-realValue b.lower.bv)
      (realValue b.upper.bv-realValue b.estimate.bv)

def wordCertified (b : Bounded) (y : ℝ) : Prop :=
  wordMatches b y ∧ 0 ≤ radius b ∧ |realValue b.estimate.bv-y|≤radius b

def pairCertified (b : Pair) (y : RealPair) : Prop :=
  wordCertified b.1 y.1 ∧ wordCertified b.2 y.2

theorem word_error (b : Bounded) (y : ℝ) (h : wordMatches b y) : wordCertified b y := by
  obtain ⟨hl,hu⟩ := h.2
  obtain ⟨he₁,he₂⟩ := nominal_enclosed b h.1
  have ha : realValue b.estimate.bv-y ≤ radius b := by
    unfold radius
    exact (sub_le_sub_left hl _).trans (le_max_left _ _)
  have hb : -(radius b) ≤ realValue b.estimate.bv-y := by
    have hb' : y-realValue b.estimate.bv ≤ radius b := by
      unfold radius
      exact (sub_le_sub_right hu _).trans (le_max_right _ _)
    linarith
  refine ⟨h,?_,abs_le.mpr ⟨hb,ha⟩⟩
  unfold radius
  exact (sub_nonneg.mpr he₁).trans (le_max_left _ _)

theorem pair_error (b : Pair) (y : RealPair) (h : pairMatches b y) : pairCertified b y :=
  ⟨word_error _ _ h.1,word_error _ _ h.2⟩

/-- All successful public forward outputs enclose classical values and JVPs,
    with exact real a-posteriori error radii for the returned estimates. -/
theorem public_forward_classical (x : Inputs) (c : Code) :
    rounded_ssa.rounded_ssa_forward x c ⦃ r => success r (fun t =>
      0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
      t.length=x.length+c.length ∧
      (∀ᶠ s in 𝓝 (0:ℝ), curveOK (inputCurve x) x.length c c.length s) ∧
      ∀ (i : Nat) (hi : i < t.val.length), DifferentiableAt ℝ (primalCurves x c i) 0 ∧
        pairCertified t.val[i] (jet (primalCurves x c i) 0)) ⦄ := by
  apply WP.spec_mono (public_forward x c)
  intro r hr t ht
  obtain ⟨hn,hcap,hlen,hm,hv⟩ := hr t ht
  obtain ⟨hok,hjets,_⟩ := accepted_forward_jets x c c.length hv
  refine ⟨hn,hcap,hlen,graph_domain_near _ _ _ _ _ (fun i _ => (input_jet x i).1) hok,?_⟩
  intro i hi
  have h := hjets i (by change i < t.length at hi; omega)
  exact ⟨h.1,pair_error _ _ (h.2.symm ▸ hm i hi)⟩

/-- Scoped successful-result contract for the entire native rounded scalar
    SSA AD API: value/JVP at every tape position, and classical gradient/HVP
    at each initial input. Every certified radius is derived from the actual
    returned finite binary64 endpoint words. No caller premise is required. -/
theorem public_ad_classical (x : Inputs) (c : Code) :
    rounded_ssa.rounded_ssa_ad x c ⦃ r => success r (fun v =>
      0 < x.length+c.length ∧ x.length+c.length ≤ exact_ssa.MAX_NODES.val ∧
      v.1.length=x.length+c.length ∧ v.2.length=x.length+c.length ∧
      (∀ᶠ s in 𝓝 (0:ℝ), curveOK (inputCurve x) x.length c c.length s) ∧
      (∀ (i : Nat) (hi : i < v.1.val.length), DifferentiableAt ℝ (primalCurves x c i) 0 ∧
        pairCertified v.1.val[i] (jet (primalCurves x c i) 0)) ∧
      (∀ (i : Nat) (hi : i < v.2.val.length), pairCertified v.2.val[i]
        (reversePrefix x.length c.length (forwardRef x c c.length).2
          (initialRef (x.length+c.length)) c.length i)) ∧
      (∀ (i : Nat) (hi : i < v.2.val.length), i < x.length → DifferentiableAt ℝ (partialCurve x c i) 0 ∧
        pairCertified v.2.val[i] (jet (partialCurve x c i) 0))) ⦄ := by
  apply WP.spec_mono (public_ad x c)
  intro r hr v he
  obtain ⟨hn,hcap,ht,ha,hv,hm,hr'⟩ := hr v he
  obtain ⟨hok,hjets,_⟩ := accepted_forward_jets x c c.length hv
  have had := accepted_reverse_jets x c hn hv
  refine ⟨hn,hcap,ht,ha,graph_domain_near _ _ _ _ _ (fun i _ => (input_jet x i).1) hok,?_,?_,?_⟩
  · intro i hi
    have h := hjets i (by change i < v.1.length at hi; omega)
    exact ⟨h.1,pair_error _ _ (h.2.symm ▸ hm i hi)⟩
  · intro i hi
    exact pair_error _ _ (hr' i hi)
  · intro i hi hix
    have h := had i hix
    exact ⟨h.1,pair_error _ _ (h.2.symm ▸ hr' i hi)⟩

end AxiomADResearch.NativeRoundedClassical
