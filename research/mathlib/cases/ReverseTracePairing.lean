import SeenAdjoint
import Mathlib.Tactic.Ring

namespace AxiomADResearch.ReverseTracePairing
open scoped BigOperators
open SeenAdjoint
variable {K : Type} [CommRing K]

def pair (a d : Dense n K) : K := ∑ j, a j*d j

theorem add_pair (a d : Dense n K) (j : Fin n) (v : K) :
    pair (denseAddAt a j v) d = pair a d + v*d j := by
  have he (i : Fin n) : denseAddAt a j v i * d i = a i*d i + if i = j then v*d j else 0 := by
    by_cases h : i = j <;> simp [denseAddAt,h,add_mul]
  simp only [pair,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem clear_pair (a d : Dense n K) (j : Fin n) :
    pair (denseClearAt a j) d = pair a d - a j*d j := by
  have he : denseClearAt a j = denseAddAt a j (-a j) := by
    funext i
    by_cases h : i = j <;> simp [denseClearAt,denseAddAt,h]
  rw [he,add_pair,neg_mul,sub_eq_add_neg]

def tangent (d : Dense n K) (edges : List (Fin n × K)) : K :=
  (edges.map fun e => e.2*d e.1).sum

theorem propagate_pair (a d : Dense n K) (edges : List (Fin n × K)) (w : K) :
    pair (densePropagate a edges w) d = pair a d + w*tangent d edges := by
  induction edges generalizing a with
  | nil => simp [densePropagate,tangent]
  | cons e es ih =>
    change pair (densePropagate (denseAddAt a e.1 (w*e.2)) es w) d = _
    rw [ih,add_pair]
    simp only [tangent,List.map_cons,List.sum_cons]
    ring

/-- Earlier native scalar slots only: no edge can target the current or a
    future destination. Repeated edges to the same earlier slot are allowed. -/
def Earlier (i : Instruction n K) : Prop := ∀ e ∈ i.edges, e.1.val < i.dst.val

theorem propagate_dst (a : Dense n K) (edges : List (Fin n × K)) (w : K) (j : Fin n)
    (h : ∀ e ∈ edges, e.1 ≠ j) : densePropagate a edges w j = a j := by
  induction edges generalizing a with
  | nil => rfl
  | cons e es ih =>
    change densePropagate (denseAddAt a e.1 (w*e.2)) es w j = a j
    rw [ih _ (fun v hv => h v (by simp [hv]))]
    simp [denseAddAt,Ne.symm (h e (by simp))]

/-- One reverse instruction conserves the pairing with the complete tangent
    tape when its scalarized edge list represents the local JVP. -/
theorem step_pair (a d : Dense n K) (i : Instruction n K) (h : Earlier i)
    (hd : d i.dst = tangent d i.edges) : pair (denseStep a i) d = pair a d := by
  unfold denseStep
  rw [clear_pair,propagate_pair,propagate_dst]
  · rw [← hd]; ring
  · intro e he hEq
    have hl := h e he
    rw [hEq] at hl
    exact (Nat.lt_irrefl _) hl

theorem sweep_pair (a d : Dense n K) (code : List (Instruction n K))
    (h : ∀ i ∈ code, Earlier i ∧ d i.dst = tangent d i.edges) :
    pair (denseRun a code) d = pair a d := by
  induction code generalizing a with
  | nil => rfl
  | cons i is ih =>
    change pair (denseRun (denseStep a i) is) d = _
    rw [ih _ (fun j hj => h j (by simp [hj]))]
    exact step_pair a d i (h i (by simp)).1 (h i (by simp)).2

theorem lazy_seeded_pair (old : Lazy n K) (d : Dense n K) (output : Fin n) (w : K)
    (code : List (Instruction n K)) (h : ∀ i ∈ code, Earlier i ∧ d i.dst = tangent d i.edges) :
    pair (observe (run (addAt (reset old) output w) code)) d = w*d output := by
  rw [reuse_correct,sweep_pair _ _ _ h,add_pair]
  simp [pair]

/-- Native add/mul local edges include both operands even for repeated reads. -/
theorem add_edges (d : Dense n K) (a b : Fin n) :
    tangent d [(a,1),(b,1)] = d a + d b := by simp [tangent]

theorem mul_edges (x d : Dense n K) (a b : Fin n) :
    tangent d [(a,x b),(b,x a)] = d a*x b + x a*d b := by
  simp [tangent,mul_comm]

theorem repeated_mul_edges (x d : Dense n K) (a : Fin n) :
    tangent d [(a,x a),(a,x a)] = 2*x a*d a := by
  simp only [tangent,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  ring

end AxiomADResearch.ReverseTracePairing
