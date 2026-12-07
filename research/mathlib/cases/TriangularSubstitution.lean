import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch.TriangularSubstitution
open scoped BigOperators
variable {K : Type} [Field K]

/-- Lower triangular rows, with a nonzero diagonal built into each extension.
The upper case is the same recurrence after reversing the index order. -/
inductive Triangle (K : Type) [Field K] : Nat → Type
  | empty : Triangle K 0
  | extend {n : Nat} (prev : Triangle K n) (row : Fin n → K)
      (diag : K) (nonzero : diag ≠ 0) : Triangle K (n+1)

def action : {n : Nat} → Triangle K n → (Fin n → K) → Fin n → K
  | 0, .empty, _ => Fin.elim0
  | _, .extend a row d _, x =>
    Fin.snoc (action a (fun i => x i.castSucc))
      ((∑ i, row i * x i.castSucc) + d * x (Fin.last _))

def solve : {n : Nat} → Triangle K n → (Fin n → K) → Fin n → K
  | 0, .empty, _ => Fin.elim0
  | _, .extend a row d _, b =>
    let x := solve a (fun i => b i.castSucc)
    Fin.snoc x ((b (Fin.last _) - ∑ i, row i * x i) / d)

theorem action_solve {n : Nat} (a : Triangle K n) (b : Fin n → K) : action a (solve a b) = b := by
  induction a with
  | empty => funext i; exact Fin.elim0 i
  | @extend n a row d hd ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [action,solve]
      field_simp
      ring
    · simp [action,solve,ih]

theorem solve_action {n : Nat} (a : Triangle K n) (x : Fin n → K) : solve a (action a x) = x := by
  induction a with
  | empty => funext i; exact Fin.elim0 i
  | @extend n a row d hd ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [action,solve,ih,hd]
    · simp [action,solve,ih]

theorem unique {n : Nat} (a : Triangle K n) (x y : Fin n → K)
    (h : action a x = action a y) : x = y := by
  rw [← solve_action a x, ← solve_action a y, h]

/-- Algebraic dual quotient used by the native substitution. -/
def quotient (v dv a da : K) : K × K := (v/a, (dv - (v/a)*da)/a)

theorem quotient_value (v dv a da : K) (h : a ≠ 0) : a*(quotient v dv a da).1 = v := by
  simp [quotient,div_eq_mul_inv, mul_comm a, mul_assoc, h]

theorem quotient_tangent (v dv a da : K) (h : a ≠ 0) :
    a*(quotient v dv a da).2 + da*(quotient v dv a da).1 = dv := by
  unfold quotient
  dsimp
  field_simp
  ring

end AxiomADResearch.TriangularSubstitution
