import NativeV4NegationGraphEval

namespace AxiomADResearch.NativeV4NegationGraphReal
open Aeneas Aeneas.Std Result native_guards v4_negation_graph
open NativeV4NegationGraphPlan NativeV4NegationProjection NativeV4NegationGraphEval NativeV4NegationNode
set_option autoImplicit false
set_option maxHeartbeats 1500000
local instance : Inhabited NegationOp := ⟨.Literal 0#u64⟩

/-- The mathematical graph semantics evaluates each original SSA operation;
    it does not use a root search, parity compression, or a compiled plan. -/
inductive GraphValue (inputs : Usize) (ops : Ops) (x : Usize → ℝ) : Usize → ℝ → Prop
  | input (r : Usize) (h : r.val < inputs.val) : GraphValue inputs ops x r (x r)
  | literal (r : Usize) (w : U64) (q : ℚ)
      (h : inputs.val ≤ r.val) (hb : r.val-inputs.val < ops.length)
      (hr : ops.val[r.val-inputs.val]! = .Literal w) (hf : wordDecode w=some q) :
      GraphValue inputs ops x r q
  | neg (r p : Usize) (v : ℝ) (h : inputs.val ≤ r.val) (hb : r.val-inputs.val < ops.length)
      (hr : ops.val[r.val-inputs.val]! = .Neg p) (hp : p.val < r.val)
      (ht : GraphValue inputs ops x p v) : GraphValue inputs ops x r (-v)

def realWord (w : U64) : ℝ := ((wordDecode w).getD 0 : ℝ)

def realFactor (odd : Bool) : ℝ := if odd then -1 else 1

def leafReal (o : Origin) (x : Usize → ℝ) : ℝ :=
  match o.leaf with
  | .Input i => x i
  | .Literal w => realWord w

theorem factor_cast (odd : Bool) : (factor odd : ℝ) = realFactor odd := by
  cases odd <;> simp [factor,realFactor]

theorem resolves_graph_value (inputs : Usize) (ops : Ops) (r : Usize) (odd : Bool)
    (o : Origin) (x : Usize → ℝ) (h : Resolves inputs ops r odd o) :
    GraphValue inputs ops x r (realFactor odd * (realFactor o.odd * leafReal o x)) := by
  induction h with
  | input r odd h =>
    cases odd <;> simpa [realFactor,leafReal] using (GraphValue.input r h : GraphValue inputs ops x r (x r))
  | literal r odd w h hb hr hf =>
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hf
    cases odd <;> simpa [realFactor,leafReal,realWord,hq] using (GraphValue.literal r w q h hb hr hq : GraphValue inputs ops x r q)
  | neg r odd p o h hb hr hp ht ih =>
    have he := GraphValue.neg r p _ h hb hr hp ih
    cases odd <;> cases ho : o.odd <;> simpa [realFactor,ho] using he

theorem graph_value_unique (inputs : Usize) (ops : Ops) (x : Usize → ℝ)
    (r : Usize) (v w : ℝ) (hv : GraphValue inputs ops x r v) (hw : GraphValue inputs ops x r w) : v=w := by
  induction hv generalizing w with
  | input r h =>
    cases hw <;> first | rfl | omega
  | literal r word q h hb hr hf =>
    cases hw with
    | input _ h' => omega
    | literal _ word' q' _ _ hr' hf' =>
      rw [hr] at hr'; cases hr'; rw [hf] at hf'; cases hf'; rfl
    | neg _ _ _ _ _ hr' _ _ => rw [hr] at hr'; contradiction
  | neg r p v h hb hr hp ht ih =>
    cases hw with
    | input _ h' => omega
    | literal _ _ _ _ _ hr' _ => rw [hr] at hr'; contradiction
    | neg _ p' v' _ _ hr' _ ht' =>
      rw [hr] at hr'; cases hr'; rw [ih _ ht']

/-- Independent active-coordinate input interpretation: inactive inputs are
    fixed; active input rank determines the perturbation coordinate. -/
def perturbed (a : Slice Bool) (x : Usize → ℝ) (delta : Nat → ℝ) (i : Usize) : ℝ :=
  x i + if a.val[i.val]! then delta (countPrefix a i.val) else 0

def selectedDelta (p : NegationPlan) (delta : Nat → ℝ) : ℝ :=
  match p.coordinate with
  | none => 0
  | some i => delta i.val

def graphModel (p : NegationPlan) (x : Usize → ℝ) (delta : Nat → ℝ) : ℝ :=
  realFactor p.origin.odd * (leafReal p.origin x + selectedDelta p delta)

theorem plan_leaf_perturbed (a : Slice Bool) (ops : Ops) (output : Usize) (p : NegationPlan)
    (h : planMatches a ops output p) (x : Usize → ℝ) (delta : Nat → ℝ) :
    leafReal p.origin (perturbed a x delta) = leafReal p.origin x + selectedDelta p delta := by
  have hleaf := resolves_leaf_valid (Slice.len a) ops output false p.origin h.1
  have hc := h.2.2.2
  cases he : p.origin.leaf with
  | Literal w =>
    have hn : p.coordinate = none := by simpa [selectedInput,he,coordinatePrefix] using hc
    simp [leafReal,he,selectedDelta,hn]
  | Input i =>
    have hi : i.val < a.length := by simpa [he] using hleaf
    by_cases ha : a.val[i.val]! = true
    · have hsome : p.coordinate.map (fun v => v.val) = some (countPrefix a i.val) := by
        rw [selectedInput,he,coordinatePrefix,ite_eq_left ⟨hi,ha⟩] at hc
        exact hc
      cases hj : p.coordinate with
      | none => simp [hj] at hsome
      | some j =>
        have hrank : j.val = countPrefix a i.val := by simpa [hj] using hsome
        simp [leafReal,he,perturbed,ha,selectedDelta,hj,hrank]
    · have hn : p.coordinate=none := by
        rw [selectedInput,he,coordinatePrefix,ite_eq_right (fun h => ha h.2)] at hc
        simpa using hc
      simp [leafReal,he,perturbed,ha,selectedDelta,hn]

theorem plan_graph_model (a : Slice Bool) (ops : Ops) (output : Usize) (p : NegationPlan)
    (h : planMatches a ops output p) (x : Usize → ℝ) (delta : Nat → ℝ) :
    GraphValue (Slice.len a) ops (perturbed a x delta) output (graphModel p x delta) := by
  have he := resolves_graph_value (Slice.len a) ops output false p.origin (perturbed a x delta) h.1
  simpa [realFactor,graphModel,plan_leaf_perturbed a ops output p h x delta] using he

/-- Coordinate partials and directional derivatives of the mathematical graph
    are taken along actual real lines in the active-coordinate space. -/
def replaceCoord (delta : Nat → ℝ) (i : Nat) (t : ℝ) (j : Nat) : ℝ :=
  if j=i then t else delta j

def directionLine (delta direction : Nat → ℝ) (t : ℝ) (j : Nat) : ℝ :=
  delta j + t*direction j

noncomputable def partialDeriv (p : NegationPlan) (x : Usize → ℝ) (delta : Nat → ℝ) (i : Nat) : ℝ :=
  deriv (fun t => graphModel p x (replaceCoord delta i t)) (delta i)

noncomputable def jvp (p : NegationPlan) (x : Usize → ℝ) (delta direction : Nat → ℝ) : ℝ :=
  deriv (fun t => graphModel p x (directionLine delta direction t)) 0

noncomputable def hvp (p : NegationPlan) (x : Usize → ℝ) (delta direction : Nat → ℝ) (i : Nat) : ℝ :=
  deriv (fun t => partialDeriv p x (directionLine delta direction t) i) 0

theorem graph_partial (p : NegationPlan) (x : Usize → ℝ) (delta : Nat → ℝ) (i : Nat) :
    partialDeriv p x delta i = if p.coordinate.map (fun v => v.val)=some i then realFactor p.origin.odd else 0 := by
  unfold partialDeriv
  cases hc : p.coordinate with
  | none => simp [graphModel,selectedDelta,hc]
  | some j =>
    by_cases he : j.val=i
    · simp only [graphModel,selectedDelta,hc,replaceCoord,he,ite_true,Option.map_some]
      simp
    · simp [graphModel,selectedDelta,hc,replaceCoord,he]

theorem graph_jvp (p : NegationPlan) (x : Usize → ℝ) (delta direction : Nat → ℝ) :
    jvp p x delta direction = realFactor p.origin.odd * selectedDelta p direction := by
  unfold jvp
  cases hc : p.coordinate with
  | none => simp [graphModel,selectedDelta,hc]
  | some i =>
    simp only [graphModel,selectedDelta,hc,directionLine]
    have h := ((((hasDerivAt_id (0:ℝ)).mul_const (direction i.val)).const_add (delta i.val)).const_add (leafReal p.origin x)).const_mul (realFactor p.origin.odd)
    simpa only [id_eq,one_mul] using h.deriv

theorem graph_hvp (p : NegationPlan) (x : Usize → ℝ) (delta direction : Nat → ℝ) (i : Nat) :
    hvp p x delta direction i=0 := by
  unfold hvp
  simp only [graph_partial]
  exact deriv_const _ _

end AxiomADResearch.NativeV4NegationGraphReal
