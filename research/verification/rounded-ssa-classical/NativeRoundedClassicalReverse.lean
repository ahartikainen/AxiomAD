import NativeRoundedClassicalForward
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Differentiated real reverse sweep and its transpose identity. No native
    arithmetic or disjoint-target assumption enters the real calculus. -/
namespace AxiomADResearch.NativeRoundedClassicalReverse
open Aeneas Aeneas.Std native_guards
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open NativeRoundedClassicalLocal NativeRoundedClassicalForward
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

noncomputable def initialCurves (n : Nat) : Curves :=
  if 0 < n then Function.update (fun _ _ => 0) (n-1) (fun _ => 1) else fun _ _ => 0

noncomputable def accumulateCurve (a : Curves) (e : CurveEdge) (seed : Curve) : Curves :=
  Function.update a e.1 (fun s => a e.1 s + seed s * e.2 s)
noncomputable def nodeCurve (a : Curves) (es : List CurveEdge) (seed : Curve) : Curves :=
  es.foldl (fun g e => accumulateCurve g e seed) a
noncomputable def reverseCurves (inputs count : Nat) (es : Coeffs) (start : Curves) : Nat → Curves
  | 0 => start
  | q+1 =>
    let k := count-(q+1)
    let a := reverseCurves inputs count es start q
    nodeCurve a (es k) (a (inputs+k))

theorem initial_jets (n : Nat) (s : ℝ) :
    ∀ i, DifferentiableAt ℝ (initialCurves n i) s ∧ jet (initialCurves n i) s = initialRef n i := by
  intro i
  unfold initialCurves initialRef
  split
  next h =>
    by_cases hi : i=n-1
    · subst i; simp [jet]
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]; simp [jet]
  next h => simp [jet]

theorem accumulate_jets (a : Curves) (r : RealTrace) (e : CurveEdge) (seed : Curve) (v : RealPair) (s : ℝ)
    (ha : ∀ i, DifferentiableAt ℝ (a i) s ∧ jet (a i) s = r i)
    (he : DifferentiableAt ℝ e.2 s) (hs : DifferentiableAt ℝ seed s ∧ jet seed s = v) :
    ∀ i, DifferentiableAt ℝ (accumulateCurve a e seed i) s ∧
      jet (accumulateCurve a e seed i) s = accumulateRef r (e.1,jet e.2 s) v i := by
  intro i
  by_cases h : i=e.1
  · subst i
    unfold accumulateCurve accumulateRef
    rw [Function.update_self,Function.update_self]
    have hd := HasDerivAt.fun_add (ha e.1).1.hasDerivAt (hs.1.hasDerivAt.fun_mul he.hasDerivAt)
    refine ⟨hd.differentiableAt,?_⟩
    rw [←(ha e.1).2,←hs.2]
    simp only [jet,addRef,mulRef,hd.deriv]
  · unfold accumulateCurve accumulateRef
    rw [Function.update_of_ne h,Function.update_of_ne h]
    exact ha i

theorem node_jets (a : Curves) (r : RealTrace) (es : List CurveEdge) (seed : Curve) (v : RealPair) (s : ℝ)
    (ha : ∀ i, DifferentiableAt ℝ (a i) s ∧ jet (a i) s = r i)
    (he : ∀ e ∈ es, DifferentiableAt ℝ e.2 s)
    (hs : DifferentiableAt ℝ seed s ∧ jet seed s = v) :
    ∀ i, DifferentiableAt ℝ (nodeCurve a es seed i) s ∧
      jet (nodeCurve a es seed i) s = nodeRef r (edgeJets es s) v i := by
  induction es generalizing a r with
  | nil => exact ha
  | cons e es ih =>
    exact ih (accumulateCurve a e seed) (accumulateRef r (e.1,jet e.2 s) v)
      (accumulate_jets a r e seed v s ha (he e (by simp)) hs)
      (fun z hz => he z (by simp [hz]))

theorem reverse_jets (inputs count : Nat) (es : Coeffs) (rs : RealEdges) (s : ℝ) (q : Nat)
    (hq : q ≤ count)
    (he : ∀ j < count, edgeJets (es j) s = rs j ∧ ∀ e ∈ es j, DifferentiableAt ℝ e.2 s) :
    ∀ i, DifferentiableAt ℝ (reverseCurves inputs count es (initialCurves (inputs+count)) q i) s ∧
      jet (reverseCurves inputs count es (initialCurves (inputs+count)) q i) s =
        reversePrefix inputs count rs (initialRef (inputs+count)) q i := by
  induction q with
  | zero => exact initial_jets _ _
  | succ q ih =>
    let k := count-(q+1)
    have hk : k < count := by dsimp [k]; omega
    have ha := ih (by omega)
    rw [reverseCurves,reversePrefix]
    rw [←(he k hk).1]
    exact node_jets _ _ _ _ _ s ha (he k hk).2 (ha (inputs+k))

noncomputable def pairing (a : Curves) (d : Nat → ℝ) (s : ℝ) (k : Nat) : ℝ :=
  ∑ i ∈ Finset.range k, a i s * d i

theorem accumulate_pairing (a : Curves) (e : CurveEdge) (seed : Curve) (d : Nat → ℝ) (s : ℝ) (k : Nat)
    (h : e.1 < k) :
    pairing (accumulateCurve a e seed) d s k = pairing a d s k + seed s * e.2 s * d e.1 := by
  unfold pairing accumulateCurve
  have he : ∀ i, (Function.update a e.1 (fun s => a e.1 s+seed s*e.2 s) i) s*d i =
      a i s*d i + if i=e.1 then seed s*e.2 s*d e.1 else 0 := by
    intro i
    by_cases hi : i=e.1
    · subst i; simp; ring
    · simp [Function.update_of_ne hi,hi]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp [h]

theorem node_pairing (a : Curves) (es : List CurveEdge) (seed : Curve) (d : Nat → ℝ) (s : ℝ) (k : Nat)
    (h : ∀ e ∈ es, e.1 < k) :
    pairing (nodeCurve a es seed) d s k = pairing a d s k + seed s * (es.map (fun e => e.2 s*d e.1)).sum := by
  induction es generalizing a with
  | nil => simp [nodeCurve]
  | cons e es ih =>
    change pairing (nodeCurve (accumulateCurve a e seed) es seed) d s k = _
    rw [ih _ (fun z hz => h z (by simp [hz])), accumulate_pairing _ _ _ _ _ _ (h e (by simp))]
    simp only [List.map_cons,List.sum_cons]
    ring

theorem step_pairing (a : Curves) (es : List CurveEdge) (d : Nat → ℝ) (s : ℝ) (k : Nat)
    (h : ∀ e ∈ es, e.1 < k) (hd : d k=(es.map (fun e => e.2 s*d e.1)).sum) :
    pairing (nodeCurve a es (a k)) d s k = pairing a d s (k+1) := by
  rw [node_pairing _ _ _ _ _ _ h,←hd]
  simp [pairing,Finset.sum_range_succ]

theorem initial_pairing (n : Nat) (d : Nat → ℝ) (s : ℝ) (hn : 0 < n) :
    pairing (initialCurves n) d s n = d (n-1) := by
  unfold pairing initialCurves
  rw [ite_eq_left hn]
  have he : ∀ i, (Function.update (fun (_ : Nat) (_ : ℝ) => (0:ℝ)) (n-1) (fun _ => 1) i) s * d i =
    if i=n-1 then d (n-1) else 0 := by
    intro i
    by_cases h : i=n-1
    · subst i; simp
    · simp [Function.update_of_ne h,h]
  simp_rw [he]
  simp [show n-1 < n by omega]

/-- The descending reverse recurrence is the transpose of the chronological
    tangent recurrence, even for repeated and shared operand occurrences. -/
theorem sweep_pairing (inputs count : Nat) (es : Coeffs) (d : Nat → ℝ) (s : ℝ) (q : Nat)
    (hn : 0 < inputs+count) (hq : q ≤ count)
    (hc : ∀ j < count, ∀ e ∈ es j, e.1 < inputs+j)
    (hd : ∀ j < count, d (inputs+j)=(es j |>.map (fun e => e.2 s*d e.1)).sum) :
    pairing (reverseCurves inputs count es (initialCurves (inputs+count)) q) d s (inputs+(count-q)) =
      d (inputs+count-1) := by
  induction q with
  | zero => simpa [reverseCurves] using initial_pairing (inputs+count) d s hn
  | succ q ih =>
    let k := count-(q+1)
    have hk : k < count := by dsimp [k]; omega
    rw [reverseCurves]
    change pairing (nodeCurve (reverseCurves inputs count es (initialCurves (inputs+count)) q) (es k)
      (reverseCurves inputs count es (initialCurves (inputs+count)) q (inputs+k))) d s (inputs+k) = _
    rw [step_pairing _ _ _ _ _ (hc k hk) (hd k hk)]
    have he : inputs+k+1=inputs+(count-q) := by dsimp [k]; omega
    rw [he]
    exact ih (by omega)

theorem basis_pairing (a : Curves) (d : Nat → ℝ) (s : ℝ) (n j : Nat)
    (hj : j < n) (hd : ∀ i < n, d i=if i=j then 1 else 0) :
    pairing a d s n = a j s := by
  unfold pairing
  calc
    _ = ∑ i ∈ Finset.range n, if i=j then a j s else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hd i (Finset.mem_range.mp hi)]
      by_cases h : i=j
      · subst i; simp
      · simp [h]
    _ = _ := by simp [hj]

end AxiomADResearch.NativeRoundedClassicalReverse
