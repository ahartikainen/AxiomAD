import NativeRoundedClassicalLocal

/-! Independent real graph semantics. The input curves can be arbitrary;
    native input words are used only when specializing to an affine line. -/
namespace AxiomADResearch.NativeRoundedClassicalForward
open Aeneas Aeneas.Std native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedClassicalLocal
open Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev Curves := Nat → Curve
abbrev Coeffs := Nat → List CurveEdge
abbrev CurveState := Curves × Coeffs

noncomputable def curveForward (base : Curves) (inputs : Nat) (c : Code) : Nat → CurveState
  | 0 => (base, fun _ => [])
  | k+1 =>
    let p := curveForward base inputs c k
    let n := codeAt c k
    (Function.update p.1 (inputs+k) (value n p.1),
     Function.update p.2 k (coefficients n p.1))

def curveOK (base : Curves) (inputs : Nat) (c : Code) (k : Nat) (s : ℝ) : Prop :=
  ∀ j < k, (∀ i ∈ indices (codeAt c j), i < inputs+j) ∧
    curveDomain (codeAt c j) (curveForward base inputs c j).1 s

theorem curve_prefix (base : Curves) (inputs : Nat) (c : Code) (k n : Nat) (h : k ≤ n) :
    (∀ i < inputs+k, (curveForward base inputs c n).1 i = (curveForward base inputs c k).1 i) ∧
    (∀ j < k, (curveForward base inputs c n).2 j = (curveForward base inputs c k).2 j) := by
  induction n with
  | zero =>
    have he : k=0 := by omega
    subst k
    exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    by_cases he : k=n+1
    · subst k; exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    obtain ⟨ht,hed⟩ := ih (by omega)
    constructor
    · intro i hi
      rw [curveForward]
      dsimp only
      rw [Function.update_of_ne (by omega)]
      exact ht i hi
    · intro j hj
      rw [curveForward]
      dsimp only
      rw [Function.update_of_ne (by omega)]
      exact hed j hj

theorem curve_input (base : Curves) (inputs : Nat) (c : Code) (n i : Nat) (hi : i < inputs) :
    (curveForward base inputs c n).1 i = base i := by
  exact (curve_prefix base inputs c 0 n (Nat.zero_le _)).1 i (by simpa using hi)

theorem curve_instruction (base : Curves) (inputs : Nat) (c : Code) (n j : Nat) (hj : j < n) :
    (curveForward base inputs c n).1 (inputs+j) = value (codeAt c j) (curveForward base inputs c j).1 ∧
    (curveForward base inputs c n).2 j = coefficients (codeAt c j) (curveForward base inputs c j).1 := by
  obtain ⟨ht,he⟩ := curve_prefix base inputs c (j+1) n (by omega)
  constructor
  · rw [ht (inputs+j) (by omega),curveForward]
    dsimp only
    rw [Function.update_self]
  · rw [he j (by omega),curveForward]
    dsimp only
    rw [Function.update_self]

theorem curve_differentiable (base : Curves) (inputs : Nat) (c : Code) (n : Nat) (s : ℝ)
    (hb : ∀ i < inputs, DifferentiableAt ℝ (base i) s) (hc : curveOK base inputs c n s) :
    ∀ i < inputs+n, DifferentiableAt ℝ ((curveForward base inputs c n).1 i) s := by
  induction n with
  | zero => intro i hi; exact hb i (by simpa using hi)
  | succ n ih =>
    have hp : curveOK base inputs c n s := fun j hj => hc j (by omega)
    intro i hi
    by_cases hj : i < inputs+n
    · rw [(curve_prefix base inputs c n (n+1) (by omega)).1 i hj]
      exact ih hp i hj
    · have he : i=inputs+n := by omega
      subst i
      rw [(curve_instruction base inputs c (n+1) n (by omega)).1]
      have hn := hc n (by omega)
      exact (value_jet _ _ _ hn.2 (fun j hj => ih hp j (hn.1 j hj))).1

theorem curve_coeff_differentiable (base : Curves) (inputs : Nat) (c : Code) (n j : Nat) (s : ℝ)
    (hb : ∀ i < inputs, DifferentiableAt ℝ (base i) s) (hc : curveOK base inputs c n s) (hj : j < n) :
    ∀ e ∈ (curveForward base inputs c n).2 j, DifferentiableAt ℝ e.2 s := by
  rw [(curve_instruction base inputs c n j hj).2]
  have h := hc j hj
  exact (coefficient_jets _ _ _ h.2 (fun i hi => curve_differentiable base inputs c j s hb
    (fun k hk => hc k (by omega)) i (h.1 i hi))).1

/-- The real recurrence established by the native proof agrees with the
    classical jets of the independently evaluated graph. -/
theorem forward_jets (x : Inputs) (c : Code) (base : Curves) (n : Nat) (s : ℝ)
    (hv : visited x c n)
    (hb : ∀ i < x.length, DifferentiableAt ℝ (base i) s ∧ jet (base i) s = inputReal x i) :
    curveOK base x.length c n s ∧
    (∀ i < x.length+n, DifferentiableAt ℝ ((curveForward base x.length c n).1 i) s ∧
      jet ((curveForward base x.length c n).1 i) s = (forwardRef x c n).1 i) ∧
    (∀ j < n, edgeJets ((curveForward base x.length c n).2 j) s = (forwardRef x c n).2 j) := by
  induction n with
  | zero => exact ⟨fun _ h => by omega,fun i hi => hb i (by simpa using hi),fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨hok,ht,hed⟩ := ih (fun j hj => hv j (by omega))
    let f := (curveForward base x.length c n).1
    let r := (forwardRef x c n).1
    let inst := codeAt c n
    have hi := hv n (by omega)
    have he : ∀ i ∈ indices inst, jets f s i = r i := fun i h => (ht i (hi.1 i h)).2
    have hdiff : ∀ i ∈ indices inst, DifferentiableAt ℝ (f i) s := fun i h => (ht i (hi.1 i h)).1
    obtain ⟨hp,he',hdom⟩ := local_congr inst (jets f s) r he
    have hd : curveDomain inst f s := (domain_eq inst f s).mp (hdom.mpr hi.2)
    have hval := value_jet inst f s hd hdiff
    have hcoef := coefficient_jets inst f s hd hdiff
    refine ⟨?_,?_,?_⟩
    · intro j hj
      by_cases hj' : j < n
      · exact hok j hj'
      · have : j=n := by omega
        subst j
        exact ⟨hi.1,hd⟩
    · intro i hi'
      by_cases h : i < x.length+n
      · rw [(curve_prefix base x.length c n (n+1) (by omega)).1 i h,
          (reference_prefix_stable x c n (n+1) (by omega)).1 i h]
        exact ht i h
      · have : i=x.length+n := by omega
        subst i
        rw [(curve_instruction base x.length c (n+1) n (by omega)).1,
          (reference_instruction x c (n+1) n (by omega)).1]
        exact ⟨hval.1,hval.2.trans hp⟩
    · intro j hj
      by_cases h : j < n
      · rw [(curve_prefix base x.length c n (n+1) (by omega)).2 j h,
          (reference_prefix_stable x c n (n+1) (by omega)).2 j h]
        exact hed j h
      · have : j=n := by omega
        subst j
        rw [(curve_instruction base x.length c (n+1) n (by omega)).2,
          (reference_instruction x c (n+1) n (by omega)).2]
        exact hcoef.2.trans he'

noncomputable def inputCurve (x : Inputs) : Curves := fun i s => (inputReal x i).1+s*(inputReal x i).2

theorem input_jet (x : Inputs) (i : Nat) : DifferentiableAt ℝ (inputCurve x i) 0 ∧
    jet (inputCurve x i) 0 = inputReal x i := by
  have h : HasDerivAt (inputCurve x i) (inputReal x i).2 0 := by
    unfold inputCurve
    simpa using HasDerivAt.fun_add (hasDerivAt_const (0:ℝ) (inputReal x i).1) ((hasDerivAt_id (0:ℝ)).mul_const (inputReal x i).2)
  exact ⟨h.differentiableAt,by unfold jet; rw [h.deriv]; simp [inputCurve]⟩

theorem accepted_forward_jets (x : Inputs) (c : Code) (n : Nat) (hv : visited x c n) :
    curveOK (inputCurve x) x.length c n 0 ∧
    (∀ i < x.length+n, DifferentiableAt ℝ ((curveForward (inputCurve x) x.length c n).1 i) 0 ∧
      jet ((curveForward (inputCurve x) x.length c n).1 i) 0 = (forwardRef x c n).1 i) ∧
    (∀ j < n, edgeJets ((curveForward (inputCurve x) x.length c n).2 j) 0 = (forwardRef x c n).2 j) :=
  forward_jets x c (inputCurve x) n 0 hv (fun i _ => input_jet x i)

theorem domain_near (n : exact_ssa_extended.Instruction) (f : Curves) (s : ℝ)
    (hd : curveDomain n f s) (hc : ∀ i ∈ indices n, ContinuousAt (f i) s) :
    ∀ᶠ u in 𝓝 s, curveDomain n f u := by
  cases n with
  | Reciprocal i => exact (hc i.val (by simp [indices])).eventually_ne hd
  | Div l r => exact (hc r.val (by simp [indices])).eventually_ne hd
  | Sqrt i => exact continuousAt_const.eventually_lt (hc i.val (by simp [indices])) hd
  | _ => exact Filter.Eventually.of_forall (fun _ => trivial)

theorem graph_domain_near (base : Curves) (inputs : Nat) (c : Code) (n : Nat) (s : ℝ)
    (hb : ∀ i < inputs, DifferentiableAt ℝ (base i) s) (hc : curveOK base inputs c n s) :
    ∀ᶠ u in 𝓝 s, curveOK base inputs c n u := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun _ j hj => by omega)
  | succ n ih =>
    have hp : curveOK base inputs c n s := fun j hj => hc j (by omega)
    have h := hc n (by omega)
    have hn := domain_near _ _ s h.2 (fun i hi => (curve_differentiable base inputs c n s hb hp i (h.1 i hi)).continuousAt)
    filter_upwards [ih hp,hn] with u hu hd
    intro j hj
    by_cases hj' : j < n
    · exact hu j hj'
    · have : j=n := by omega
      subst j
      exact ⟨h.1,hd⟩

end AxiomADResearch.NativeRoundedClassicalForward
