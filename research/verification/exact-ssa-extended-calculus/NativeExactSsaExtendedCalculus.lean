import ExactSsaExtended
import Mathlib.Analysis.SpecialFunctions.Sqrt
import NativeExactSsaTransposeCalculus

namespace AxiomADResearch.NativeExactSsaExtendedCalculus
open Aeneas Aeneas.Std native_guards
open exact_ssa_extended (Instruction)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev Curve := ℝ → ℝ
abbrev RealEdge := Nat × Curve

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
noncomputable def coefficients (n : Instruction) (f : Nat → Curve) : List RealEdge :=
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

def targets (n : Instruction) : List Nat :=
  match n with
  | .Add l r | .Sub l r | .Mul l r | .Div l r => [l.val,r.val]
  | .Neg i | .Square i | .Reciprocal i | .Sqrt i => [i.val]
  | .Fma l r t => [l.val,r.val,t.val]

def domain (n : Instruction) (f : Nat → Curve) (s : ℝ) : Prop :=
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
    (hd : domain n f s) (h : ∀ i ∈ targets n, HasDerivAt (f i) (d i) s) :
    HasDerivAt (value n f) (tangent n f d s) s := by
  cases n with
  | Add l r =>
    have hl := h l.val (by simp [targets]); have hr := h r.val (by simp [targets])
    convert hl.add hr using 1 <;> first | rfl | simp [tangent,coefficients]
  | Sub l r =>
    have hl := h l.val (by simp [targets]); have hr := h r.val (by simp [targets])
    convert hl.sub hr using 1 <;> first | rfl | simp [tangent,coefficients,sub_eq_add_neg]
  | Mul l r =>
    have hl := h l.val (by simp [targets]); have hr := h r.val (by simp [targets])
    convert hl.mul hr using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; ring)
  | Neg i =>
    have hi := h i.val (by simp [targets])
    convert hi.neg using 1 <;> first | rfl | simp [tangent,coefficients]
  | Square i =>
    have hi := h i.val (by simp [targets])
    convert hi.mul hi using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; ring)
  | Reciprocal i =>
    have hi := h i.val (by simp [targets])
    have hn : f i.val s ≠ 0 := hd
    convert (hasDerivAt_const s (1:ℝ)).div hi hn using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; ring)
  | Div l r =>
    have hl := h l.val (by simp [targets]); have hr := h r.val (by simp [targets])
    have hn : f r.val s ≠ 0 := hd
    convert hl.div hr hn using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; field_simp [hn] ; ring)
  | Fma l r t =>
    have hl := h l.val (by simp [targets]); have hr := h r.val (by simp [targets]); have ht := h t.val (by simp [targets])
    convert (hl.mul hr).add ht using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; ring)
  | Sqrt i =>
    have hi := h i.val (by simp [targets])
    have hp : 0 < f i.val s := hd
    convert hi.sqrt hp.ne' using 1 <;> first | rfl | (simp [value,tangent,coefficients] ; ring)

/-- Coefficient curves are differentiable throughout the admitted real
    domain, a necessary ingredient of classical second-order reverse AD. -/
theorem coefficient_differentiable (n : Instruction) (f : Nat → Curve) (s : ℝ)
    (hd : domain n f s) (h : ∀ i ∈ targets n, DifferentiableAt ℝ (f i) s)
    (e : RealEdge) (he : e ∈ coefficients n f) : DifferentiableAt ℝ e.2 s := by
  cases n with
  | Add l r => simp only [coefficients,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he; rcases he with he | he <;> subst e <;> exact differentiableAt_const _
  | Sub l r => simp only [coefficients,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he; rcases he with he | he <;> subst e <;> exact differentiableAt_const _
  | Mul l r =>
    simp only [coefficients,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with he | he <;> subst e <;> apply h <;> simp [targets]
  | Neg i => simp only [coefficients,List.mem_singleton] at he; subst e; exact differentiableAt_const _
  | Square i =>
    simp only [coefficients,List.mem_singleton] at he; subst e
    exact (h i.val (by simp [targets])).const_mul 2
  | Reciprocal i =>
    simp only [coefficients,List.mem_singleton] at he; subst e
    have hn : f i.val s ≠ 0 := hd
    exact (differentiableAt_const (c:=(-1:ℝ))).div ((h i.val (by simp [targets])).pow 2) (pow_ne_zero _ hn)
  | Div l r =>
    simp only [coefficients,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
    have hn : f r.val s ≠ 0 := hd
    rcases he with he | he <;> subst e
    · exact (differentiableAt_const (c:=(1:ℝ))).div (h r.val (by simp [targets])) hn
    · exact (h l.val (by simp [targets])).neg.div ((h r.val (by simp [targets])).pow 2) (pow_ne_zero _ hn)
  | Fma l r t =>
    simp only [coefficients,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with he | he | he <;> subst e
    · exact h r.val (by simp [targets])
    · exact h l.val (by simp [targets])
    · exact differentiableAt_const _
  | Sqrt i =>
    simp only [coefficients,List.mem_singleton] at he; subst e
    have hp : 0 < f i.val s := hd
    have hn : 2*Real.sqrt (f i.val s) ≠ 0 := by positivity
    exact (differentiableAt_const (c:=(1:ℝ))).div (((h i.val (by simp [targets])).sqrt hp.ne').const_mul 2) hn

open NativeExactSsaTransposeCalculus (pairing pairing_update)

noncomputable def accumulateCurve (a : List Curve) (seed : Curve) (e : RealEdge) : List Curve :=
  a.set e.1 (fun s => a[e.1]! s + seed s * e.2 s)

noncomputable def foldEdges (a : List Curve) (seed : Curve) (edges : List RealEdge) : List Curve :=
  edges.foldl (fun g e => accumulateCurve g seed e) a

theorem fold_length (a : List Curve) (seed : Curve) (edges : List RealEdge) :
    (foldEdges a seed edges).length=a.length := by
  induction edges generalizing a with
  | nil => rfl
  | cons e es ih =>
    change (foldEdges (accumulateCurve a seed e) seed es).length=a.length
    rw [ih]; simp [accumulateCurve]

/-- The order and multiplicity of the operand occurrences are retained,
    including two or three references to the same target. -/
theorem fold_pairing (a : List Curve) (seed : Curve) (edges : List RealEdge)
    (d : Nat → ℝ) (s : ℝ) (k : Nat) (hk : k≤a.length)
    (h : ∀ e ∈ edges, e.1<k) :
    pairing (foldEdges a seed edges) d s k = pairing a d s k +
      seed s * (edges.map (fun e => e.2 s*d e.1)).sum := by
  induction edges generalizing a with
  | nil => simp [foldEdges]
  | cons e es ih =>
    have he := h e (by simp)
    have hs : ∀ z ∈ es, z.1<k := by intro z hz; exact h z (by simp [hz])
    change pairing (foldEdges (accumulateCurve a seed e) seed es) d s k = _
    rw [ih _ (by simpa [accumulateCurve] using hk) hs]
    unfold accumulateCurve
    rw [pairing_update _ d s k _ _ he hk]
    simp only [List.map_cons,List.sum_cons]
    ring

/-- One complete generalized transpose step. This identity has no
    restriction on the arity or algebraic formula of the local operation. -/
theorem step_pairing (a : List Curve) (edges : List RealEdge) (d : Nat → ℝ) (s : ℝ) (k : Nat)
    (hk : k<a.length) (h : ∀ e ∈ edges, e.1<k)
    (hd : d k=(edges.map (fun e => e.2 s*d e.1)).sum) :
    pairing (foldEdges a a[k]! edges) d s k=pairing a d s (k+1) := by
  rw [fold_pairing _ _ _ _ _ _ (by omega) h,←hd]
  simp [pairing,Finset.sum_range_succ]

/-- The real reverse sweep uses the ordered local coefficient lists for
    any chronological graph. The last tape coordinate is the scalar objective. -/
noncomputable def sweep (edges : List (List RealEdge)) (inputs : Nat) : Nat → List Curve :=
  Nat.rec ((List.replicate (inputs+edges.length) (fun _ => 0)).set (inputs+edges.length-1) (fun _ => 1))
    (fun q a =>
      let k := edges.length-(q+1)
      foldEdges a a[inputs+k]! edges[k]!)

theorem sweep_length (edges : List (List RealEdge)) (inputs q : Nat) :
    (sweep edges inputs q).length=inputs+edges.length := by
  induction q with
  | zero => simp [sweep]
  | succ q ih =>
    change (foldEdges (sweep edges inputs q) _ _).length=_
    rw [fold_length,ih]

/-- Global transpose identity for arbitrary arities, including the unary,
    binary and ternary arithmetic operators. No distinct-edge assumption. -/
theorem sweep_pairing (edges : List (List RealEdge)) (inputs q : Nat) (d : Nat→ℝ) (s : ℝ)
    (hn : 0 < inputs+edges.length) (hq : q≤edges.length)
    (hc : ∀ i < edges.length, ∀ e ∈ edges[i]!, e.1 < inputs+i)
    (hd : ∀ i < edges.length, d (inputs+i)=(edges[i]!.map (fun e => e.2 s*d e.1)).sum) :
    pairing (sweep edges inputs q) d s (inputs+edges.length-q)=d (inputs+edges.length-1) := by
  induction q with
  | zero =>
    let n:=inputs+edges.length
    have he : (List.replicate n (fun _ : ℝ => (0:ℝ))).set (n-1) (fun _ => 1) =
        (List.replicate n (fun _ : ℝ => (0:ℝ))).set (n-1)
          (fun z => (List.replicate n (fun _ : ℝ => (0:ℝ)))[n-1]! z+1) := by
      congr 1
      funext z
      have hb : n-1<(List.replicate n (fun _ : ℝ => (0:ℝ))).length := by simp; omega
      rw [getElem!_pos (List.replicate n (fun _ : ℝ => (0:ℝ))) _ hb]
      simp
    change pairing ((List.replicate n (fun _ : ℝ => (0:ℝ))).set (n-1) (fun _ => 1)) d s n=d (n-1)
    rw [he,pairing_update _ d s n (n-1) _ (by omega) (by simp)]
    have hz : pairing (List.replicate n (fun _ : ℝ => (0:ℝ))) d s n=0 := by
      unfold pairing
      apply Finset.sum_eq_zero
      intro i hi
      have hb : i<(List.replicate n (fun _ : ℝ => (0:ℝ))).length := by simpa using Finset.mem_range.mp hi
      rw [getElem!_pos (List.replicate n (fun _ : ℝ => (0:ℝ))) _ hb]
      simp
    simp [hz]
  | succ q ih =>
    let k:=edges.length-(q+1)
    have hk : k<edges.length := by unfold k; omega
    have hs : inputs+edges.length-(q+1)=inputs+k := by unfold k; omega
    have hp : inputs+k+1=inputs+edges.length-q := by unfold k; omega
    rw [hs]
    change pairing (foldEdges (sweep edges inputs q) (sweep edges inputs q)[inputs+k]! edges[k]!) d s (inputs+k)=_
    rw [step_pairing _ _ _ _ _ (by rw [sweep_length]; omega) (hc k hk) (hd k hk),hp]
    exact ih (by omega)

end AxiomADResearch.NativeExactSsaExtendedCalculus
