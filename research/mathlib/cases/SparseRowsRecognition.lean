import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AxiomADResearch.SparseRows

open scoped BigOperators
variable {K : Type} [Field K] [DecidableEq K] {m n : Nat}

/-- Retain only nonzero column/value pairs. Each row is materialized. -/
def row (A : Matrix (Fin m) (Fin n) K) (i : Fin m) : List (Fin n × K) :=
  ((List.finRange n).filter (fun j => decide (A i j ≠ 0))).map (fun j => (j,A i j))

def compile (A : Matrix (Fin m) (Fin n) K) : Vector (List (Fin n × K)) m :=
  Vector.ofFn (row A)

def runRow (r : List (Fin n × K)) (x : Fin n → K) : K :=
  (r.map (fun p => p.2 * x p.1)).sum

def applyPlan (p : Vector (List (Fin n × K)) m) (x : Fin n → K) : Fin m → K :=
  fun i => runRow (p.get i) x

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem filtered_sum (f x : Fin n → K) (l : List (Fin n)) :
    ((l.filter (fun j => decide (f j ≠ 0))).map (fun j => f j * x j)).sum =
      (l.map (fun j => f j * x j)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : f j = 0
    · have hp : decide (f j ≠ 0) = false := by simp [h]
      rw [hp]
      simpa only [Bool.false_eq_true, ite_false, h, zero_mul, zero_add] using ih
    · have hp : decide (f j ≠ 0) = true := by simp [h]
      rw [hp]
      simp only [ite_true, List.map_cons, List.sum_cons, ih]

theorem action (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) :
    applyPlan (compile A) x = A.mulVec x := by
  funext i
  simp only [applyPlan, compile, get_ofFn', runRow, row, List.map_map, Function.comp_def]
  rw [filtered_sum]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rfl

theorem stored_nonzero (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (p : Fin n × K)
    (hp : p ∈ (compile A).get i) : p.2 ≠ 0 := by
  simp only [compile, get_ofFn', row, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq] at hp
  obtain ⟨j,hj,rfl⟩ := hp
  exact hj

#eval do
  let a : Matrix (Fin 4) (Fin 4) ℚ := fun i j => if i = j then 2 else 0
  let p := compile a
  unless p.toList.all (fun r => r.length == 1) do throw (IO.userError "sparse storage")
  unless applyPlan p (fun j => j.val + 1) 3 == 8 do throw (IO.userError "sparse action")
  let z : Matrix (Fin 2) (Fin 0) ℚ := fun _ j => Fin.elim0 j
  unless applyPlan (compile z) (fun j => Fin.elim0 j) 0 == 0 do throw (IO.userError "empty row")
  IO.println "PASS sparse storage and action fixtures"

end AxiomADResearch.SparseRows
