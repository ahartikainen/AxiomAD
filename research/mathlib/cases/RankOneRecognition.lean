import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Prod

namespace AxiomADResearch.RankOne

open scoped BigOperators

variable {K : Type} [Field K] [DecidableEq K]
variable {m n : Nat}

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := by
  exact Vector.getElem_ofFn i.isLt

/-- The factor dimensions are part of the type, and cannot be interchanged. -/
structure Plan (K : Type) (m n : Nat) where
  left : Vector K m
  right : Vector K n

/-- Candidate factors using a nonzero pivot. Candidates are checked independently. -/
def candidate (A : Matrix (Fin m) (Fin n) K) : Plan K m n :=
  match ((List.finRange m).flatMap fun i => (List.finRange n).map fun j => (i,j)).find?
      (fun p => decide (A p.1 p.2 ≠ 0)) with
  | none => ⟨Vector.ofFn (fun _ => 0), Vector.ofFn (fun _ => 0)⟩
  | some (r,c) => ⟨Vector.ofFn (fun i => A i c), Vector.ofFn (fun j => A r j / A r c)⟩

def check (A : Matrix (Fin m) (Fin n) K) (p : Plan K m n) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j =>
    decide (A i j = p.left.get i * p.right.get j)

theorem check_iff (A : Matrix (Fin m) (Fin n) K) (p : Plan K m n) :
    check A p = true ↔ ∀ i j, A i j = p.left.get i * p.right.get j := by
  simp [check, List.all_eq_true]

/-- Exact, shape-safe recognition; failure retains the original matrix. This is
for fixed exact coefficients, not a floating-point tolerance or active matrix. -/
def recognize (A : Matrix (Fin m) (Fin n) K) : Option (Plan K m n) :=
  let p := candidate A
  if check A p then some p else none

theorem recognize_sound (A : Matrix (Fin m) (Fin n) K) (p : Plan K m n)
    (h : recognize A = some p) : ∀ i j, A i j = p.left.get i * p.right.get j := by
  change (if check A (candidate A) then some (candidate A) else none) = some p at h
  split at h
  next hc =>
    cases h
    exact (check_iff A _).mp hc
  next => contradiction

/-- If all entries are zero (also covers empty dimensions), the search succeeds. -/
theorem recognize_zero (A : Matrix (Fin m) (Fin n) K) (hz : ∀ i j, A i j = 0) :
    ∃ p, recognize A = some p := by
  have hc : check A (candidate A) = true := by
    unfold candidate
    split <;> simp [check_iff, hz, get_ofFn']
  exact ⟨candidate A, by simp [recognize, hc]⟩

/-- Any genuinely separable matrix is recognized, regardless of which nonzero
pivot is selected. This is exact rank-at-most-one, not approximate rank. -/
theorem recognize_complete (A : Matrix (Fin m) (Fin n) K) (u : Fin m → K)
    (v : Fin n → K) (hA : ∀ i j, A i j = u i * v j) : ∃ p, recognize A = some p := by
  have hc : check A (candidate A) = true := by
    unfold candidate
    split
    next h =>
      have hn := List.find?_eq_none.mp h
      apply (check_iff A _).mpr
      intro i j
      have hm : (i,j) ∈ (List.finRange m).flatMap (fun i => (List.finRange n).map fun j => (i,j)) := by
        simp
      have hz := hn (i,j) hm
      simpa [get_ofFn'] using hz
    next r c h =>
      have hn := List.find?_some h
      have hp : A r c ≠ 0 := of_decide_eq_true hn
      have hu : u r ≠ 0 := by
        intro h; exact hp (by simp [hA, h])
      have hv : v c ≠ 0 := by
        intro h; exact hp (by simp [hA, h])
      apply (check_iff A _).mpr
      intro i j
      simp only [get_ofFn', hA]
      field_simp [hu, hv]
  exact ⟨candidate A, by simp [recognize, hc]⟩

/-- A single shared dot product plus a row scale; no full matrix allocation. -/
def applyPlan (p : Plan K m n) (x : Fin n → K) : Fin m → K :=
  let d := dotProduct (fun j => p.right.get j) x
  fun i => p.left.get i * d

def transposePlan (p : Plan K m n) : Plan K n m := ⟨p.right,p.left⟩

theorem recognized_action (A : Matrix (Fin m) (Fin n) K) (p : Plan K m n)
    (h : recognize A = some p) (x : Fin n → K) : A.mulVec x = applyPlan p x := by
  funext i
  simp only [Matrix.mulVec, applyPlan, dotProduct, recognize_sound A p h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem recognized_transpose (A : Matrix (Fin m) (Fin n) K) (p : Plan K m n)
    (h : recognize A = some p) (x : Fin m → K) : A.transpose.mulVec x = applyPlan (transposePlan p) x := by
  funext j
  simp only [Matrix.mulVec, Matrix.transpose_apply, applyPlan, transposePlan, dotProduct,
    recognize_sound A p h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- Executable regressions for pivot selection, zero/empty matrices,
-- rejection of a full-rank matrix and the materialized action.
#eval do
  let r := recognize (fun i j : Fin 3 => (i.val : ℚ) * (j.val : ℚ))
  unless r.isSome do throw (IO.userError "nonzero rank-one recognition")
  unless (recognize (fun _ _ : Fin 2 => (0 : ℚ))).isSome do
    throw (IO.userError "zero recognition")
  unless (recognize (fun (_ : Fin 0) (_ : Fin 2) => (0 : ℚ))).isSome do
    throw (IO.userError "empty recognition")
  unless (recognize (fun i j : Fin 2 => if i = j then (1 : ℚ) else 0)).isNone do
    throw (IO.userError "full rank rejection")
  let some p := r | throw (IO.userError "missing plan")
  unless applyPlan p (fun _ => 1) 2 == 6 do throw (IO.userError "rank-one action")
  IO.println "PASS exact rational recognition and application fixtures"

end AxiomADResearch.RankOne
