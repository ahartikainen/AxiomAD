import NativeRoundedReverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Independent real calculus for the rounded SSA instruction set. -/
namespace AxiomADResearch.NativeRoundedClassicalLocal
open Aeneas Aeneas.Std native_guards
open NativeRoundedLocal
open exact_ssa_extended (Instruction)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
abbrev Curve := ℝ → ℝ
abbrev CurveEdge := Nat × Curve

/-- Independent real semantics: no machine words or native dispatch. -/
noncomputable def value (n : Instruction) (f : Nat → Curve) : Curve :=
  match n with
  | .Add l r => fun s => f l.val s+f r.val s
  | .Sub l r => fun s => f l.val s-f r.val s
  | .Mul l r => fun s => f l.val s*f r.val s
  | .Neg i => fun s => -f i.val s
  | .Square i => fun s => f i.val s*f i.val s
  | .Reciprocal i => fun s => 1/f i.val s
  | .Div l r => fun s => f l.val s/f r.val s
  | .Fma l r t => fun s => f l.val s*f r.val s+f t.val s
  | .Sqrt i => fun s => Real.sqrt (f i.val s)

/-- One coefficient for each operand occurrence, in source order. In
    particular repeated operands contribute separately. -/
noncomputable def coefficients (n : Instruction) (f : Nat → Curve) : List CurveEdge :=
  match n with
  | .Add l r => [(l.val,fun _ => 1),(r.val,fun _ => 1)]
  | .Sub l r => [(l.val,fun _ => 1),(r.val,fun _ => -1)]
  | .Mul l r => [(l.val,f r.val),(r.val,f l.val)]
  | .Neg i => [(i.val,fun _ => -1)]
  | .Square i => [(i.val,fun s => 2*f i.val s)]
  | .Reciprocal i => [(i.val,fun s => -1/(f i.val s)^2)]
  | .Div l r => [(l.val,fun s => 1/f r.val s),(r.val,fun s => -(f l.val s)/(f r.val s)^2)]
  | .Fma l r t => [(l.val,f r.val),(r.val,f l.val),(t.val,fun _ => 1)]
  | .Sqrt i => [(i.val,fun s => 1/(2*Real.sqrt (f i.val s)))]

abbrev targets := NativeRoundedLocal.indices

def curveDomain (n : Instruction) (f : Nat → Curve) (s : ℝ) : Prop :=
  match n with
  | .Reciprocal i => f i.val s ≠ 0
  | .Div _ r => f r.val s ≠ 0
  | .Sqrt i => 0 < f i.val s
  | _ => True

theorem coefficient_targets (n : Instruction) (f : Nat → Curve) :
    (coefficients n f).map Prod.fst=targets n := by cases n <;> rfl

noncomputable def tangent (n : Instruction) (f : Nat → Curve) (d : Nat → ℝ) (s : ℝ) : ℝ :=
  ((coefficients n f).map (fun e => e.2 s * d e.1)).sum

/-- Chain rule on arbitrary differentiable operand curves. The ordered sum
    is a genuine derivative of the independently defined real operation. -/
theorem local_chain (n : Instruction) (f : Nat → Curve) (d : Nat → ℝ) (s : ℝ)
    (hd : curveDomain n f s) (h : ∀ i ∈ targets n, HasDerivAt (f i) (d i) s) :
    HasDerivAt (value n f) (tangent n f d s) s := by
  cases n with
  | Add l r =>
    have hl := h l.val (by simp [indices]); have hr := h r.val (by simp [indices])
    simpa [value,tangent,coefficients] using (HasDerivAt.fun_add hl hr)
  | Sub l r =>
    have hl := h l.val (by simp [indices]); have hr := h r.val (by simp [indices])
    simpa [value,tangent,coefficients,sub_eq_add_neg] using (HasDerivAt.fun_sub hl hr)
  | Mul l r =>
    have hl := h l.val (by simp [indices]); have hr := h r.val (by simp [indices])
    convert hl.mul hr using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; ring)
  | Neg i =>
    have hi := h i.val (by simp [indices])
    simpa [value,tangent,coefficients] using (HasDerivAt.fun_neg hi)
  | Square i =>
    have hi := h i.val (by simp [indices])
    convert hi.mul hi using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; ring)
  | Reciprocal i =>
    have hi := h i.val (by simp [indices])
    have hn : f i.val s ≠ 0 := hd
    convert (hasDerivAt_const s (1:ℝ)).div hi hn using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; ring)
  | Div l r =>
    have hl := h l.val (by simp [indices]); have hr := h r.val (by simp [indices])
    have hn : f r.val s ≠ 0 := hd
    convert hl.div hr hn using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; field_simp [hn] ; ring)
  | Fma l r t =>
    have hl := h l.val (by simp [indices]); have hr := h r.val (by simp [indices]); have ht := h t.val (by simp [indices])
    convert HasDerivAt.fun_add (hl.fun_mul hr) ht using 1 <;> first | rfl | (simp [value,tangent,coefficients]; ring)
  | Sqrt i =>
    have hi := h i.val (by simp [indices])
    have hp : 0 < f i.val s := hd
    convert hi.sqrt hp.ne' using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; ring)


/-- Values and ordinary derivatives of real curves, not a native recurrence. -/
noncomputable def jet (f : Curve) (s : ℝ) : RealPair := (f s, deriv f s)
noncomputable def jets (f : Nat → Curve) (s : ℝ) : Nat → RealPair := fun i => jet (f i) s
noncomputable def edgeJets (es : List CurveEdge) (s : ℝ) : List RealEdge :=
  es.map (fun e => (e.1, jet e.2 s))

theorem domain_eq (n : Instruction) (f : Nat → Curve) (s : ℝ) :
    domain n (jets f s) ↔ curveDomain n f s := by cases n <;> rfl

theorem local_congr (n : Instruction) (a b : Nat → RealPair)
    (h : ∀ i ∈ indices n, a i = b i) :
    realPair n a = realPair n b ∧ realEdges n a = realEdges n b ∧ (domain n a ↔ domain n b) := by
  cases n <;> simp_all [indices,realPair,realEdges,domain]

theorem value_jet (n : Instruction) (f : Nat → Curve) (s : ℝ)
    (hd : curveDomain n f s) (h : ∀ i ∈ indices n, DifferentiableAt ℝ (f i) s) :
    DifferentiableAt ℝ (value n f) s ∧ jet (value n f) s = realPair n (jets f s) := by
  have ht := local_chain n f (fun i => deriv (f i) s) s hd (fun i hi => (h i hi).hasDerivAt)
  refine ⟨ht.differentiableAt,?_⟩
  unfold jet
  rw [ht.deriv]
  cases n <;> simp [value,tangent,coefficients,realPair,jets,jet] <;> try ring
  case Div l r =>
    have hn : f r.val s ≠ 0 := hd
    field_simp [hn]

theorem coefficient_jets (n : Instruction) (f : Nat → Curve) (s : ℝ)
    (hd : curveDomain n f s) (h : ∀ i ∈ indices n, DifferentiableAt ℝ (f i) s) :
    (∀ e ∈ coefficients n f, DifferentiableAt ℝ e.2 s) ∧
    edgeJets (coefficients n f) s = realEdges n (jets f s) := by
  cases n with
  | Add l r => simp [coefficients,edgeJets,jet,realEdges]
  | Sub l r => simp [coefficients,edgeJets,jet,realEdges]
  | Mul l r => simp [coefficients,edgeJets,jet,realEdges,jets,h l.val (by simp [indices]), h r.val (by simp [indices])]
  | Neg i => simp [coefficients,edgeJets,jet,realEdges]
  | Square i =>
    have hi := (h i.val (by simp [indices])).hasDerivAt.const_mul 2
    simp [coefficients,edgeJets,jet,realEdges,jets,hi.differentiableAt,hi.deriv]
  | Reciprocal i =>
    have hn : f i.val s ≠ 0 := hd
    have hi := (hasDerivAt_const s (-1:ℝ)).div ((h i.val (by simp [indices])).hasDerivAt.pow 2) (pow_ne_zero _ hn)
    have hder : HasDerivAt (fun t => -1 / (f i.val t)^2) (2 * deriv (f i.val) s / (f i.val s)^3) s := by
      convert hi using 1 <;> first | rfl | (simp only [Pi.pow_apply]; field_simp [hn]; ring)
    simp [coefficients,edgeJets,jet,realEdges,jets,hder.differentiableAt,hder.deriv]
  | Div l r =>
    have hn : f r.val s ≠ 0 := hd
    have hl := (h l.val (by simp [indices])).hasDerivAt
    have hr := (h r.val (by simp [indices])).hasDerivAt
    have ha := (hasDerivAt_const s (1:ℝ)).div hr hn
    have hb := (HasDerivAt.neg hl).div (hr.pow 2) (pow_ne_zero _ hn)
    have ha' : HasDerivAt (fun t => 1/f r.val t) (-deriv (f r.val) s/(f r.val s)^2) s := by
      convert ha using 1 <;> ring
    have hb' : HasDerivAt (fun t => -(f l.val t)/(f r.val t)^2)
        (2*f l.val s*deriv (f r.val) s/(f r.val s)^3-deriv (f l.val) s/(f r.val s)^2) s := by
      convert hb using 1 <;> first | rfl | (simp only [Pi.pow_apply,Pi.neg_apply]; field_simp [hn]; ring)
    constructor
    · intro e he
      simp only [coefficients,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with he | he <;> subst e
      · exact ha'.differentiableAt
      · exact hb'.differentiableAt
    · simp only [coefficients,edgeJets,List.map_cons,List.map_nil,jet,realEdges,jets,ha'.deriv,hb'.deriv]
  | Fma l r t => simp [coefficients,edgeJets,jet,realEdges,jets,h l.val (by simp [indices]), h r.val (by simp [indices])]
  | Sqrt i =>
    have hp : 0 < f i.val s := hd
    have hs : 0 < Real.sqrt (f i.val s) := Real.sqrt_pos.2 hp
    have hi := ((h i.val (by simp [indices])).hasDerivAt.sqrt hp.ne').const_mul 2
    have hj := (hasDerivAt_const s (1:ℝ)).div hi (by positivity)
    have hk : HasDerivAt (fun t => 1/(2*Real.sqrt (f i.val t)))
        (-deriv (f i.val) s/(4*(Real.sqrt (f i.val s))^3)) s := by
      convert hj using 1 <;> first | rfl | (field_simp [hs.ne']; ring)
    constructor
    · intro e he; simp only [coefficients,List.mem_singleton] at he; subst e
      exact hk.differentiableAt
    · simp only [coefficients,edgeJets,List.map_cons,List.map_nil,jet,realEdges,jets,hk.deriv]

end AxiomADResearch.NativeRoundedClassicalLocal
