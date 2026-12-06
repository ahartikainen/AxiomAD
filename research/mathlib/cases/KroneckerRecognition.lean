import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch.Kronecker

open scoped BigOperators
variable {K : Type} [Field K] [DecidableEq K] {m n p q : Nat}

abbrev Big (K : Type) (m n p q : Nat) := Matrix (Fin m × Fin p) (Fin n × Fin q) K

/-- Factors are stored as nested shape-typed vectors, independently of the input. -/
structure Factors (K : Type) (m n p q : Nat) where
  left : Vector (Vector K n) m
  right : Vector (Vector K q) p

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def materialize (A : Big K m n p q) (r : Fin m × Fin p) (c : Fin n × Fin q) : Factors K m n p q :=
  ⟨Vector.ofFn (fun i => Vector.ofFn (fun j => A (i,r.2) (j,c.2))),
   Vector.ofFn (fun k => Vector.ofFn (fun l => A (r.1,k) (c.1,l) / A r c))⟩

def entry (f : Factors K m n p q) (r : Fin m × Fin p) (c : Fin n × Fin q) : K :=
  (f.left.get r.1).get c.1 * (f.right.get r.2).get c.2

def indices (a b : Nat) : List (Fin a × Fin b) :=
  (List.finRange a).flatMap fun i => (List.finRange b).map fun j => (i,j)

private theorem mem_indices (r : Fin m × Fin p) : r ∈ indices m p := by
  rcases r with ⟨i,j⟩
  simp [indices]

def findPivot (A : Big K m n p q) : Option ((Fin m × Fin p) × (Fin n × Fin q)) :=
  ((indices m p).flatMap (fun r => (indices n q).map (fun c => (r,c)))).find?
    (fun rc => decide (A rc.1 rc.2 ≠ 0))

def candidate (A : Big K m n p q) : Factors K m n p q :=
  match findPivot A with
  | some (r,c) => materialize A r c
  | none => ⟨Vector.ofFn (fun _ => Vector.ofFn (fun _ => 0)),
             Vector.ofFn (fun _ => Vector.ofFn (fun _ => 0))⟩

def check (A : Big K m n p q) (f : Factors K m n p q) : Bool :=
  (indices m p).all fun r => (indices n q).all fun c => decide (A r c = entry f r c)

theorem check_iff (A : Big K m n p q) (f : Factors K m n p q) :
    check A f = true ↔ ∀ r c, A r c = entry f r c := by
  simp only [check, List.all_eq_true, mem_indices, forall_const, decide_eq_true_eq]

def recognize (A : Big K m n p q) : Option (Factors K m n p q) :=
  let f := candidate A
  if check A f then some f else none

theorem recognized (A : Big K m n p q) (f : Factors K m n p q) (h : recognize A = some f) :
    ∀ r c, A r c = entry f r c := by
  change (if check A (candidate A) then some (candidate A) else none) = some f at h
  split at h
  next hc => cases h; exact (check_iff A _).mp hc
  next => contradiction

/-- Completeness for exact Kronecker-separable matrices with the stated product
index convention. No approximation or unknown factor shape search. -/
theorem complete (A : Big K m n p q) (U : Matrix (Fin m) (Fin n) K)
    (V : Matrix (Fin p) (Fin q) K) (hA : ∀ r c, A r c = U r.1 c.1 * V r.2 c.2) :
    ∃ f, recognize A = some f := by
  have hc : check A (candidate A) = true := by
    unfold candidate
    split
    next r c hp =>
      have hn : A r c ≠ 0 := by
        unfold findPivot at hp
        have hh := List.find?_some hp
        exact of_decide_eq_true hh
      have hu : U r.1 c.1 ≠ 0 := by intro h; exact hn (by simp [hA, h])
      have hv : V r.2 c.2 ≠ 0 := by intro h; exact hn (by simp [hA, h])
      apply (check_iff A _).mpr
      intro i j
      simp only [entry, materialize, get_ofFn', hA]
      field_simp [hu, hv]
    next hp =>
      have hn := List.find?_eq_none.mp hp
      apply (check_iff A _).mpr
      intro r c
      have hm : (r,c) ∈ (indices m p).flatMap (fun i => (indices n q).map (fun j => (i,j))) := by
        simp [mem_indices]
      simpa [entry, get_ofFn'] using hn (r,c) hm
  exact ⟨candidate A, by simp only [recognize, hc, ite_true]⟩

/-- Compute V*X first, then apply U across the other axis. -/
def action (f : Factors K m n p q) (x : Fin n × Fin q → K) : Fin m × Fin p → K :=
  let mid := Vector.ofFn (fun j : Fin n => Vector.ofFn (fun k : Fin p =>
    ∑ l : Fin q, (f.right.get k).get l * x (j,l)))
  fun r => ∑ j : Fin n, (f.left.get r.1).get j * (mid.get j).get r.2

theorem recognized_action (A : Big K m n p q) (f : Factors K m n p q) (h : recognize A = some f)
    (x : Fin n × Fin q → K) : action f x = A.mulVec x := by
  funext r
  simp only [action, get_ofFn', Matrix.mulVec, dotProduct, recognized A f h, entry, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Swap factor row/column dimensions; neither a full Kronecker matrix nor
its transpose is materialized. -/
def transposeFactors (f : Factors K m n p q) : Factors K n m q p :=
  ⟨Vector.ofFn (fun j => Vector.ofFn (fun i => (f.left.get i).get j)),
   Vector.ofFn (fun l => Vector.ofFn (fun k => (f.right.get k).get l))⟩

omit [DecidableEq K] in
theorem transpose_entry (f : Factors K m n p q) (r : Fin m × Fin p) (c : Fin n × Fin q) :
    entry (transposeFactors f) c r = entry f r c := by
  simp only [entry, transposeFactors, get_ofFn']

omit [DecidableEq K] in
theorem factor_action (f : Factors K m n p q) (x : Fin n × Fin q → K) :
    action f x = Matrix.mulVec (fun r c => entry f r c) x := by
  funext r
  simp only [action, get_ofFn', Matrix.mulVec, dotProduct, entry, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem recognized_transpose (A : Big K m n p q) (f : Factors K m n p q)
    (h : recognize A = some f) (w : Fin m × Fin p → K) :
    action (transposeFactors f) w = A.transpose.mulVec w := by
  rw [factor_action]
  have he : (fun c r => entry (transposeFactors f) c r : Big K n m q p) = A.transpose := by
    ext c r
    rw [transpose_entry, Matrix.transpose_apply, recognized A f h r c]
  rw [he]

#eval do
  let a : Big ℚ 2 2 2 2 := fun r c => (r.1.val + c.1.val + 1) * (r.2.val + c.2.val + 2)
  let some f := recognize a | throw (IO.userError "Kronecker rejected")
  unless (indices 2 2).all (fun r => action f (fun _ => 1) r == a.mulVec (fun _ => 1) r) do
    throw (IO.userError "Kronecker action")
  unless (indices 2 2).all (fun c => action (transposeFactors f) (fun _ => 1) c == a.transpose.mulVec (fun _ => 1) c) do
    throw (IO.userError "Kronecker transpose action")
  let bad : Big ℚ 2 2 2 2 := fun r c => if r.1 = r.2 && c.1 = c.2 then 1 else 0
  unless (recognize bad).isNone do throw (IO.userError "nonseparable matrix accepted")
  IO.println "PASS Kronecker recognition and action fixtures"

end AxiomADResearch.Kronecker
