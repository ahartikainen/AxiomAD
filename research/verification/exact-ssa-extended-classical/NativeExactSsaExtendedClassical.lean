import NativeExactSsaExtendedGraphCurves

namespace AxiomADResearch.NativeExactSsaExtendedClassical
open Aeneas Aeneas.Std Result native_guards
open NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof (Pair)
open NativeExactMatvecProof (Words)
open NativeExactSsaForwardProof (CurveMatches Tape inputCurve)
open NativeExactSsaSeedProof (ListMatches)
open NativeExactSsaExtendedTraversal NativeExactSsaExtendedAdmission
open NativeExactSsaExtendedCalculus NativeExactSsaExtendedCurves NativeExactSsaExtendedGraphCurves
open NativeExactSsaTransposeCalculus (basis_pairing)
open exact_ssa_extended (Instruction)
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem input_curves_length (f : Nat→Curve) (n : Nat) : (inputCurves f n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (inputCurves f n++[f n]).length=n+1
    simp [ih]

theorem input_curves_get (f : Nat→Curve) (n j : Nat) (hj : j<n) : (inputCurves f n)[j]! =f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (inputCurves f n++[f n])[j]! =f j
    by_cases h : j<n
    · rw [List.getElem!_append_left _ _ _ (by rw [input_curves_length]; exact h)]
      exact ih h
    · have he : j=n := by omega
      subst j
      rw [List.getElem!_append_right _ _ _ (by rw [input_curves_length])]
      simp [input_curves_length]

theorem trace_lengths (base : List Curve) (c : Code) (n : Nat) :
    (realForward base c n).1.length=base.length+n ∧ (realForward base c n).2.length=n := by
  induction n with
  | zero => simp [realForward]
  | succ n ih =>
    change ((realForward base c n).1++[value c.val[n]! (fun j=>(realForward base c n).1[j]!)]).length=base.length+(n+1) ∧
      ((realForward base c n).2++[coefficients c.val[n]! (fun j=>(realForward base c n).1[j]!)]).length=n+1
    simp only [List.length_append,List.length_singleton,ih.1,ih.2,Nat.add_assoc,and_self]

theorem trace_old (base : List Curve) (c : Code) (n j : Nat) (hj : j<base.length+n) :
    (realForward base c (n+1)).1[j]! =(realForward base c n).1[j]! := by
  change ((realForward base c n).1++[_])[j]! =_
  rw [List.getElem!_append_left _ _ _ (by rw [(trace_lengths base c n).1]; exact hj)]

theorem trace_stable (base : List Curve) (c : Code) (j n total : Nat) (hj : j<base.length+n) (hn : n≤total) :
    (realForward base c total).1[j]! =(realForward base c n).1[j]! := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ,trace_old _ _ _ _ (by omega),ih (by omega)]

theorem trace_last (base : List Curve) (c : Code) (i : Nat) :
    (realForward base c (i+1)).1[base.length+i]! =value c.val[i]! (fun j=>(realForward base c i).1[j]!) := by
  change ((realForward base c i).1++[value c.val[i]! (fun j=>(realForward base c i).1[j]!)])[base.length+i]! =_
  rw [List.getElem!_append_right _ _ _ (by rw [(trace_lengths base c i).1])]
  simp [(trace_lengths base c i).1]

theorem edge_old (base : List Curve) (c : Code) (n j : Nat) (hj : j<n) :
    (realForward base c (n+1)).2[j]! =(realForward base c n).2[j]! := by
  change ((realForward base c n).2++[_])[j]! =_
  rw [List.getElem!_append_left _ _ _ (by rw [(trace_lengths base c n).2]; exact hj)]

theorem edge_stable (base : List Curve) (c : Code) (j n total : Nat) (hj : j<n) (hn : n≤total) :
    (realForward base c total).2[j]! =(realForward base c n).2[j]! := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ,edge_old _ _ _ _ (by omega),ih (by omega)]

theorem edge_coord (base : List Curve) (c : Code) (i n : Nat) (hi : i<n) :
    (realForward base c n).2[i]! =coefficients c.val[i]! (fun j=>(realForward base c i).1[j]!) := by
  rw [edge_stable base c i (i+1) n (by omega) (by omega)]
  change ((realForward base c i).2++[coefficients c.val[i]! (fun j=>(realForward base c i).1[j]!)])[i]! =_
  rw [List.getElem!_append_right _ _ _ (by rw [(trace_lengths base c i).2])]
  simp [(trace_lengths base c i).2]

/-- The real graph is chronological and every executed mathematical primitive
    is defined at the given point. This condition does not require that
    nearby real evaluations be representable in binary64. -/
def TraceOK (base : List Curve) (c : Code) (n : Nat) (s : ℝ) : Prop :=
  ∀ i<n, (∀ j ∈ targets c.val[i]!, j<base.length+i) ∧
    domain c.val[i]! (fun j=>(realForward base c i).1[j]!) s

theorem domain_near (n : Instruction) (f : Nat→Curve)
    (hd : domain n f 0) (h : ∀ i ∈ targets n, ContinuousAt (f i) 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), domain n f s := by
  cases n with
  | Reciprocal i => exact (h i.val (by simp [targets])).eventually_ne hd
  | Div l r => exact (h r.val (by simp [targets])).eventually_ne hd
  | Sqrt i => exact continuousAt_const.eventually_lt (h i.val (by simp [targets])) hd
  | Add l r | Sub l r | Mul l r | Neg l | Square l | Fma l r t =>
    exact Filter.Eventually.of_forall (fun _=>trivial)

/-- Every accepted graph has a real neighbourhood on which its primitive
    domains and chronological references remain valid. -/
theorem accepted_near (tr : List Pair) (base : List Curve) (c : Code) (n : Nat) (out : Forward)
    (hm : ListMatches tr base) (hp : forwardPrefix tr c n (some out)) :
    ∀ᶠ s in 𝓝 (0:ℝ), TraceOK base c n s := by
  induction n generalizing out with
  | zero => exact Filter.Eventually.of_forall (fun _ i hi=>by omega)
  | succ n ih =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some a =>
      obtain ⟨p,hp',h⟩ := h
      cases p with
      | none => contradiction
      | some z =>
        have ha := forward_prefix_matches tr base c n a hm ho
        have hz := local_matches a.1 (realForward base c n).1 _ z ha.1 hp'
        have hc : ∀ j ∈ targets c.val[n]!, ContinuousAt (realForward base c n).1[j]! 0 := by
          intro j hj
          have hb := hz.1 j hj
          have hj' : j<a.1.length := by rw [ha.1.1]; exact hb
          obtain ⟨_,d,_,_,_,hd⟩ := ha.1.2 j hj'
          exact hd.continuousAt
        have hnear := domain_near _ _ hz.2.1 hc
        filter_upwards [ih a ho,hnear] with s hprev hnew
        intro i hi
        by_cases hb : i<n
        · exact hprev i hb
        · have he : i=n := by omega
          subst i
          exact ⟨fun j hj => by rw [←(trace_lengths base c n).1]; exact hz.1 j hj,hnew⟩

-- Local point-value congruence, including domain and tangent coefficients.
theorem value_agree (n : Instruction) (f g : Nat→Curve) (s u : ℝ)
    (h : ∀ j ∈ targets n, f j s=g j u) : value n f s=value n g u := by
  cases n <;> simp_all [targets,value]

theorem domain_agree (n : Instruction) (f g : Nat→Curve) (s u : ℝ)
    (h : ∀ j ∈ targets n, f j s=g j u) : domain n f s ↔ domain n g u := by
  cases n <;> simp_all [targets,domain]

theorem tangent_agree (n : Instruction) (f g : Nat→Curve) (d : Nat→ℝ) (s u : ℝ)
    (h : ∀ j ∈ targets n, f j s=g j u) : tangent n f d s=tangent n g d u := by
  cases n <;> simp_all [targets,tangent,coefficients]

/-- Two arbitrary real evaluations with identical starting values agree at
    every corresponding tape position. -/
theorem trace_agree (base alt : List Curve) (c : Code) (s u : ℝ) (n : Nat)
    (hl : base.length=alt.length) (hb : ∀ i<base.length, base[i]! s=alt[i]! u)
    (hc : TraceOK base c n s) :
    ∀ i<base.length+n, (realForward base c n).1[i]! s=(realForward alt c n).1[i]! u := by
  induction n with
  | zero => intro i hi; exact hb i (by simpa using hi)
  | succ n ih =>
    have hp : TraceOK base c n s := fun i hi=>hc i (by omega)
    intro i hi
    by_cases hj : i<base.length+n
    · rw [trace_old _ _ _ _ hj,trace_old _ _ _ _ (by rw [←hl]; exact hj)]
      exact ih hp i hj
    · have he : i=base.length+n := by omega
      subst i
      rw [trace_last,hl,trace_last]
      apply value_agree
      intro j hj
      exact ih hp j ((hc n (by omega)).1 j hj)

theorem trace_ok_agree (base alt : List Curve) (c : Code) (s u : ℝ) (n : Nat)
    (hl : base.length=alt.length) (hb : ∀ i<base.length, base[i]! s=alt[i]! u)
    (hc : TraceOK base c n s) : TraceOK alt c n u := by
  intro i hi
  have h := hc i hi
  refine ⟨by simpa only [←hl] using h.1,?_⟩
  apply (domain_agree _ _ _ s u (fun j hj => trace_agree base alt c s u i hl hb (fun k hk=>hc k (by omega)) j (h.1 j hj))).mp h.2

/-- Classical differentiability of the independently evaluated graph at
    all tape positions whenever its primitive domains hold. -/
theorem trace_differentiable (base : List Curve) (c : Code) (s : ℝ) (n : Nat)
    (hb : ∀ i<base.length, DifferentiableAt ℝ base[i]! s) (hc : TraceOK base c n s) :
    ∀ i<base.length+n, DifferentiableAt ℝ (realForward base c n).1[i]! s := by
  induction n with
  | zero => intro i hi; exact hb i (by simpa using hi)
  | succ n ih =>
    have hp : TraceOK base c n s := fun i hi=>hc i (by omega)
    intro i hi
    by_cases hj : i<base.length+n
    · rw [trace_old _ _ _ _ hj]; exact ih hp i hj
    · have he : i=base.length+n := by omega
      subst i
      rw [trace_last]
      have hn := hc n (by omega)
      exact (local_chain _ _ (fun j=>deriv (realForward base c n).1[j]! s) s hn.2
        (fun j hj=>(ih hp j (hn.1 j hj)).hasDerivAt)).differentiableAt

-- Transfer the tangent equation to the full tape, using stable positions.
theorem trace_tangent (base alt : List Curve) (c : Code) (s u : ℝ) (n i : Nat)
    (hi : i<n) (hl : base.length=alt.length) (hb : ∀ j<base.length, base[j]! s=alt[j]! u)
    (hc : TraceOK base c n s) (hf : ∀ j<alt.length, DifferentiableAt ℝ alt[j]! u) :
    let d := fun j=>deriv (realForward alt c n).1[j]! u
    d (base.length+i)=((realForward base c n).2[i]!.map (fun e=>e.2 s*d e.1)).sum := by
  dsimp only
  have ha := trace_ok_agree base alt c s u n hl hb hc
  have hci := hc i hi
  have hai := ha i hi
  rw [hl,trace_stable alt c (alt.length+i) (i+1) n (by omega) (by omega),trace_last,edge_coord _ _ _ _ hi]
  have hd : ∀ j ∈ targets c.val[i]!, HasDerivAt (realForward alt c i).1[j]!
      (deriv (realForward alt c n).1[j]! u) u := by
    intro j hj
    have hb' := hai.1 j hj
    rw [trace_stable alt c j i n hb' (by omega)]
    exact (trace_differentiable alt c u i hf (fun k hk=>ha k (by omega)) j hb').hasDerivAt
  rw [(local_chain _ _ _ _ hai.2 hd).deriv]
  exact tangent_agree _ _ _ _ u s (fun j hj=>(trace_agree base alt c s u i hl hb (fun k hk=>hc k (by omega)) j (hci.1 j hj)).symm)

/-- Independently defined classical partial derivative, using actual real
    evaluation under a coordinate perturbation, not an AD recurrence. -/
noncomputable def perturb (x : Words) (j : Nat) (s : ℝ) : List Curve :=
  inputCurves (fun i u=>inputCurve x.val[i]! s + if i=j then u else 0) x.length

noncomputable def partialCurve (x : Words) (c : Code) (j : Nat) (s : ℝ) : ℝ :=
  deriv ((realForward (perturb x j s) c c.length).1[size x c-1]!) 0

theorem classical_partial (x : Words) (c : Code) (j : Nat) (s : ℝ) (hj : j<x.length)
    (hv : valid x c) (hc : TraceOK (inputCurves (fun i=>inputCurve x.val[i]!) x.length) c c.length s) :
    (sweep (realTrace x c).2 x.length c.length)[j]! s=partialCurve x c j s := by
  let base := inputCurves (fun i=>inputCurve x.val[i]!) x.length
  let alt := perturb x j s
  let d : Nat→ℝ := fun i=>deriv (realForward alt c c.length).1[i]! (0:ℝ)
  have hbase : base.length=x.length := input_curves_length _ _
  have halt : alt.length=x.length := input_curves_length _ _
  have hl : base.length=alt.length := hbase.trans halt.symm
  have hb : ∀ i<base.length, base[i]! s=alt[i]! 0 := by
    intro i hi
    have hi' : i<x.length := by omega
    dsimp only [base,alt,perturb]
    rw [input_curves_get _ _ _ hi',input_curves_get _ _ _ hi']
    by_cases h : i=j <;> simp [h]
  have hf : ∀ i<alt.length, DifferentiableAt ℝ alt[i]! 0 := by
    intro i hi
    have hi' : i<x.length := by omega
    dsimp only [alt,perturb]
    rw [input_curves_get _ _ _ hi']
    by_cases h : i=j <;> simp only [h,ite_true,ite_false] <;> fun_prop
  have hlen : (realTrace x c).2.length=c.length := (trace_lengths base c c.length).2
  have hchron : ∀ i<(realTrace x c).2.length, ∀ e ∈ (realTrace x c).2[i]!, e.1<x.length+i := by
    intro i hi e he
    rw [hlen] at hi
    change e ∈ (realForward base c c.length).2[i]! at he
    rw [edge_coord _ _ _ _ hi] at he
    have hm : e.1 ∈ targets c.val[i]! := by rw [←coefficient_targets _ (fun k=>(realForward base c i).1[k]!)]; exact List.mem_map.mpr ⟨e,he,rfl⟩
    rw [←hbase]
    exact (hc i hi).1 e.1 hm
  have htan : ∀ i<(realTrace x c).2.length, d (x.length+i)=((realTrace x c).2[i]!.map (fun e=>e.2 s*d e.1)).sum := by
    intro i hi
    rw [hlen] at hi
    rw [←hbase]
    exact trace_tangent base alt c s 0 c.length i hi hl hb hc hf
  have hinit : ∀ i<x.length, d i=if i=j then 1 else 0 := by
    intro i hi
    have hh : i<alt.length+0 := by omega
    change deriv (realForward alt c c.length).1[i]! 0=_
    rw [trace_stable alt c i 0 c.length hh (Nat.zero_le _)]
    change deriv alt[i]! 0=_
    dsimp only [alt,perturb]
    rw [input_curves_get _ _ _ hi]
    by_cases he : i=j <;> simp [he]
  have hp := sweep_pairing (realTrace x c).2 x.length c.length d s
    (by rw [hlen]; exact hv.1) (by rw [hlen]) hchron htan
  rw [show x.length+(realTrace x c).2.length-c.length=x.length from by omega,
    basis_pairing _ _ _ _ _ hj hinit,hlen] at hp
  exact hp

theorem accepted_classical (x : Words) (c : Code) (t a : Tape) (hp : nativePolicy x c (some (t,a))) :
    ∀ j<x.length, CurveMatches a.val[j]! (partialCurve x c j) := by
  have hm := policy_curves x c t a hp
  have hs := policy_shape x c (some (t,a)) hp t a rfl
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), TraceOK (inputCurves (fun i=>inputCurve x.val[i]!) x.length) c c.length s := by
    unfold nativePolicy adPolicy at hp
    split at hp
    next hv =>
      obtain ⟨o,ho,h⟩ := hp
      cases o with
      | none => contradiction
      | some tr =>
        obtain ⟨p,hp',h⟩ := h
        cases p with
        | none => contradiction
        | some f => exact accepted_near tr _ c c.length f (input_prefix_matches x x.length tr ho) hp'
    next => contradiction
  intro j hj
  have hb : j<a.val.length := by have h : a.val.length=size x c := hs.2.2.trans hs.2.1; unfold size at h; omega
  obtain ⟨v,d,hv,hd,hvalue,hderiv⟩ := hm.2.2 j hb
  have he : (sweep (realTrace x c).2 x.length c.length)[j]! =ᶠ[𝓝 (0:ℝ)] partialCurve x c j := by
    filter_upwards [hnear] with s hc
    exact classical_partial x c j s hj hs.1 hc
  exact ⟨v,d,hv,hd,he.symm.self_of_nhds.trans hvalue,hderiv.congr_of_eventuallyEq he.symm⟩

def classicalPost (x : Words) (c : Code) (r : Option (Tape×Tape)) : Prop :=
  shapePost x c r ∧ ∀ t a, r=some (t,a) → ListMatches t.val (realTrace x c).1 ∧
    ∀ j<x.length, CurveMatches a.val[j]! (partialCurve x c j)

/-- End-to-end exact native refinement: classical values and JVP at every
    tape position, and classical gradient and HVP at every initial input.
    No caller-supplied domain or success assumption. -/
theorem classical_complete (x : Words) (c : Code) :
    CompletePolicyRefinement (exact_ssa_extended.exact_ssa_extended_ad x c) (nativePolicy x c) (classicalPost x c) := by
  apply complete_policy_refinement _ (native_functional x c)
  apply WP.spec_mono (run_spec x c)
  intro r hr
  refine ⟨hr,policy_shape x c r hr,?_⟩
  intro t a he; subst r
  exact ⟨(policy_curves x c t a hr).1,accepted_classical x c t a hr⟩

end AxiomADResearch.NativeExactSsaExtendedClassical
