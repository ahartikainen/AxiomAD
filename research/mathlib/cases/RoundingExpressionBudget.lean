import AxiomAD.Expr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch

open scoped BigOperators

/-- rho is a real-valued rounding abstraction; delta must bound local error.
This deliberately does not assert an IEEE rounding contract on all reals. -/
theorem round_add_error_bound (rho delta : Real → Real) (a b p q ea eb : Real)
    (hr : |rho (a+b) - (a+b)| ≤ delta (a+b)) (ha : |a-p| ≤ ea) (hb : |b-q| ≤ eb) :
    |rho (a+b) - (p+q)| ≤ delta (a+b) + (ea+eb) := by
  calc
    _ ≤ |rho (a+b) - (a+b)| + |(a+b)-(p+q)| := abs_sub_le _ _ _
    _ ≤ delta (a+b) + (ea+eb) := by
      apply add_le_add hr
      rw [show (a+b)-(p+q) = (a-p)+(b-q) by ring]
      exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem round_mul_error_bound (rho delta : Real → Real) (a b p q ea eb : Real)
    (hr : |rho (a*b) - a*b| ≤ delta (a*b)) (ha : |a-p| ≤ ea) (hb : |b-q| ≤ eb) :
    |rho (a*b) - p*q| ≤ delta (a*b) + (|a| * eb + ea * |q|) := by
  calc
    _ ≤ |rho (a*b) - a*b| + |a*b-p*q| := abs_sub_le _ _ _
    _ ≤ delta (a*b) + (|a| * eb + ea * |q|) := by
      apply add_le_add hr
      rw [show a*b-p*q = a*(b-q)+(a-p)*q by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))

theorem round_neg_error_bound (rho delta : Real → Real) (a p ea : Real)
    (hr : |rho (-a) - (-a)| ≤ delta (-a)) (ha : |a-p| ≤ ea) :
    |rho (-a) - (-p)| ≤ delta (-a) + ea := by
  calc
    _ ≤ |rho (-a) - (-a)| + |(-a)-(-p)| := abs_sub_le _ _ _
    _ ≤ _ := by
      apply add_le_add hr
      rwa [show (-a)-(-p) = -(a-p) by ring, abs_neg]

open AxiomAD

noncomputable def roundedEval (rho : Real → Real) (x : Env Real) : Expr → Real
  | .lit c => rho (Expr.eval x (.lit c))
  | .input i => x i
  | .add a b => rho (roundedEval rho x a + roundedEval rho x b)
  | .mul a b => rho (roundedEval rho x a * roundedEval rho x b)
  | .neg a => rho (-roundedEval rho x a)

/-- A compositional, a posteriori bound. The exact operand magnitudes may
later be replaced by certified interval upper bounds. -/
noncomputable def roundingBudget (rho delta : Real → Real) (x xhat : Env Real) : Expr → Real
  | .lit c => delta (Expr.eval x (.lit c))
  | .input i => |xhat i - x i|
  | .add a b => delta (roundedEval rho xhat a + roundedEval rho xhat b) +
      (roundingBudget rho delta x xhat a + roundingBudget rho delta x xhat b)
  | .mul a b => delta (roundedEval rho xhat a * roundedEval rho xhat b) +
      (|roundedEval rho xhat a| * roundingBudget rho delta x xhat b +
        roundingBudget rho delta x xhat a * |Expr.eval x b|)
  | .neg a => delta (-roundedEval rho xhat a) + roundingBudget rho delta x xhat a

theorem rounded_expr_error_bound (rho delta : Real → Real) (x xhat : Env Real)
    (hr : ∀ r, |rho r-r| ≤ delta r) (e : Expr) :
    |roundedEval rho xhat e - Expr.eval x e| ≤ roundingBudget rho delta x xhat e := by
  induction e with
  | lit c => exact hr (Expr.eval x (.lit c))
  | input i => exact le_rfl
  | add a b ha hb => exact round_add_error_bound rho delta _ _ _ _ _ _ (hr _) ha hb
  | mul a b ha hb => exact round_mul_error_bound rho delta _ _ _ _ _ _ (hr _) ha hb
  | neg a ha => exact round_neg_error_bound rho delta _ _ _ (hr _) ha

/-- Applies to evaluating the actual symbolic directional expression, whose
exact semantics equals the production polynomial jet. Not a rounded jet tape. -/
theorem rounded_directional_error_bound (rho delta : Real → Real) (x xhat : Env Real)
    (hr : ∀ r, |rho r-r| ≤ delta r) (e : Expr) (seed : Nat → Expr) :
    |roundedEval rho xhat (e.directional seed) - (Expr.jet x (fun i => Expr.eval x (seed i)) e).2| ≤
      roundingBudget rho delta x xhat (e.directional seed) := by
  rw [← Expr.directional_correct]
  exact rounded_expr_error_bound rho delta x xhat hr _

theorem fused_round_error_bound (rho delta : Real → Real) (a b c : Real)
    (hr : ∀ r, |rho r-r| ≤ delta r) :
    |rho (a*b+c) - (a*b+c)| ≤ delta (a*b+c) := hr _

theorem unfused_round_error_bound (rho delta : Real → Real) (a b c : Real)
    (hr : ∀ r, |rho r-r| ≤ delta r) :
    |rho (rho (a*b)+c) - (a*b+c)| ≤ delta (rho (a*b)+c) + delta (a*b) := by
  calc
    _ ≤ |rho (rho (a*b)+c) - (rho (a*b)+c)| + |rho (a*b)+c-(a*b+c)| := abs_sub_le _ _ _
    _ ≤ _ := by
      apply add_le_add (hr _)
      rw [show rho (a*b)+c-(a*b+c) = rho (a*b)-a*b by ring]
      exact hr _

end AxiomADResearch
