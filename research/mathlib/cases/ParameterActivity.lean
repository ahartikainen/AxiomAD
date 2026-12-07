import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AxiomADResearch.ParameterActivity
open scoped BigOperators

/-- Exact dependency abstraction: a pure primitive is inactive when all of
    its arguments and its coefficient source are inactive. Partial primitive
    guards must still be evaluated; this abstraction only concerns values. -/
inductive Expr (α : Type) where
  | fixed : α → Expr α
  | parameter : Nat → Expr α
  | unary : (α → α) → Expr α → Expr α
  | binary : (α → α → α) → Expr α → Expr α → Expr α

def Expr.active : Expr α → Bool
  | .fixed _ => false
  | .parameter _ => true
  | .unary _ a => a.active
  | .binary _ a b => a.active || b.active

def Expr.eval (p : Nat → α) : Expr α → α
  | .fixed a => a
  | .parameter i => p i
  | .unary f a => f (a.eval p)
  | .binary f a b => f (a.eval p) (b.eval p)

theorem inactive_independent (e : Expr α) (h : e.active = false) (p q : Nat → α) :
    e.eval p = e.eval q := by
  induction e with
  | fixed a => rfl
  | parameter i => simp [Expr.active] at h
  | unary f a ih => exact congrArg f (ih (by simpa [Expr.active] using h))
  | binary f a b iha ihb =>
    have hh : a.active = false ∧ b.active = false := by simpa [Expr.active] using h
    simp only [Expr.eval, iha hh.1, ihb hh.2]

theorem inactive_direction_zero (e : Expr ℝ) (h : e.active = false)
    (curve : ℝ → Nat → ℝ) (t : ℝ) : HasDerivAt (fun u => e.eval (curve u)) 0 t := by
  have he : (fun u => e.eval (curve u)) = fun _ => e.eval (curve t) := by
    funext u
    exact inactive_independent e h _ _
  rw [he]
  exact hasDerivAt_const t _

/-- Removing adjoints for fixed inputs preserves the pairing against every
    admissible parameter-induced tangent. Repeated indices are not deduped. -/
theorem prune_inactive_pairing {n : Nat} (active : Fin n → Bool) (w v : Fin n → ℝ)
    (h : ∀ i, active i = false → v i = 0) :
    (∑ i, (if active i then w i else 0) * v i) = ∑ i, w i * v i := by
  apply Finset.sum_congr rfl
  intro i _
  cases hi : active i
  · simp [h i hi]
  · simp

theorem zero_tangent_mul (x y : ℝ) : (0 * y + x * 0 : ℝ) = 0 := by simp

theorem zero_tangent_add (x y : ℝ) (hx : x = 0) (hy : y = 0) : x + y = 0 := by simp [hx,hy]

end AxiomADResearch.ParameterActivity
