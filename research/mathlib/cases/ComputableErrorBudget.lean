import AxiomAD.Expr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AxiomADResearch

open AxiomAD

/-- The state stores an approximate value and a nonnegative error radius.
The radius calculation must itself be evaluated exactly or rounded outward. -/
structure Ball where
  value : Real
  radius : Real

def Ball.encloses (a : Ball) (x : Real) : Prop := |a.value - x| ≤ a.radius

noncomputable def Ball.add (rho delta : Real → Real) (a b : Ball) : Ball :=
  ⟨rho (a.value + b.value), delta (a.value + b.value) + (a.radius + b.radius)⟩

noncomputable def Ball.mul (rho delta : Real → Real) (a b : Ball) : Ball :=
  ⟨rho (a.value * b.value), delta (a.value * b.value) +
    (|a.value| * b.radius + a.radius * (|b.value| + b.radius))⟩

noncomputable def Ball.neg (rho delta : Real → Real) (a : Ball) : Ball :=
  ⟨rho (-a.value), delta (-a.value) + a.radius⟩

theorem Ball.add_sound (rho delta : Real → Real) (a b : Ball) (x y : Real)
    (hr : ∀ z, |rho z - z| ≤ delta z) (ha : a.encloses x) (hb : b.encloses y) :
    (a.add rho delta b).encloses (x+y) := by
  change |rho (a.value+b.value) - (x+y)| ≤ _
  calc
    _ ≤ |rho (a.value+b.value)-(a.value+b.value)| + |(a.value+b.value)-(x+y)| := abs_sub_le _ _ _
    _ ≤ _ := by
      apply add_le_add (hr _)
      rw [show (a.value+b.value)-(x+y) = (a.value-x)+(b.value-y) by ring]
      exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Ball.mul_sound (rho delta : Real → Real) (a b : Ball) (x y : Real)
    (hr : ∀ z, |rho z - z| ≤ delta z) (ha : a.encloses x) (hb : b.encloses y) :
    (a.mul rho delta b).encloses (x*y) := by
  have hae : 0 ≤ a.radius := (abs_nonneg _).trans ha
  have hby : |y| ≤ |b.value| + b.radius := by
    calc
      |y| = |b.value + (y-b.value)| := by congr 1; ring
      _ ≤ |b.value| + |y-b.value| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm y b.value]; exact add_le_add le_rfl hb
  change |rho (a.value*b.value) - x*y| ≤ _
  calc
    _ ≤ |rho (a.value*b.value)-a.value*b.value| + |a.value*b.value-x*y| := abs_sub_le _ _ _
    _ ≤ _ := by
      apply add_le_add (hr _)
      rw [show a.value*b.value-x*y = a.value*(b.value-y)+(a.value-x)*y by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hby hae))

theorem Ball.neg_sound (rho delta : Real → Real) (a : Ball) (x : Real)
    (hr : ∀ z, |rho z - z| ≤ delta z) (ha : a.encloses x) :
    (a.neg rho delta).encloses (-x) := by
  change |rho (-a.value) - (-x)| ≤ _
  calc
    _ ≤ |rho (-a.value)-(-a.value)| + |(-a.value)-(-x)| := abs_sub_le _ _ _
    _ ≤ _ := by
      apply add_le_add (hr _)
      rw [show (-a.value)-(-x) = -(a.value-x) by ring, abs_neg]
      exact ha

/-- A one-pass abstract evaluation with a radius computed from approximate
operands and supplied local error bounds, never exact intermediate values. -/
noncomputable def ballEval (rho delta : Real → Real) (x : Nat → Ball) : Expr → Ball
  | .lit c => let r := Expr.eval (fun _ => (0 : Real)) (.lit c); ⟨rho r,delta r⟩
  | .input i => x i
  | .add a b => (ballEval rho delta x a).add rho delta (ballEval rho delta x b)
  | .mul a b => (ballEval rho delta x a).mul rho delta (ballEval rho delta x b)
  | .neg a => (ballEval rho delta x a).neg rho delta

theorem ballEval_sound (rho delta : Real → Real) (x : Nat → Ball) (exactX : Env Real)
    (hr : ∀ z, |rho z - z| ≤ delta z) (hx : ∀ i, (x i).encloses (exactX i)) (e : Expr) :
    (ballEval rho delta x e).encloses (Expr.eval exactX e) := by
  induction e with
  | lit c => exact hr _
  | input i => exact hx i
  | add a b ha hb => exact Ball.add_sound rho delta _ _ _ _ hr ha hb
  | mul a b ha hb => exact Ball.mul_sound rho delta _ _ _ _ hr ha hb
  | neg a ha => exact Ball.neg_sound rho delta _ _ hr ha

/-- Quantify the finite-precision disagreement of two exact-equivalent
expressions, conditional on their local rounding contracts. -/
theorem equivalent_rewrite_error (rho delta : Real → Real) (x : Nat → Ball) (exactX : Env Real)
    (hr : ∀ z, |rho z - z| ≤ delta z) (hx : ∀ i, (x i).encloses (exactX i))
    (e f : Expr) (he : Expr.eval exactX e = Expr.eval exactX f) :
    |(ballEval rho delta x e).value - (ballEval rho delta x f).value| ≤
      (ballEval rho delta x e).radius + (ballEval rho delta x f).radius := by
  have h1 := ballEval_sound rho delta x exactX hr hx e
  have h2 := ballEval_sound rho delta x exactX hr hx f
  rw [← he] at h2
  calc
    _ ≤ |(ballEval rho delta x e).value - Expr.eval exactX e| +
        |Expr.eval exactX e - (ballEval rho delta x f).value| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm (Expr.eval exactX e)]; exact add_le_add h1 h2

/-- A verified tolerance gate for a candidate rewrite, not a claim that the
real equivalence test or the rounding contract is automatically available. -/
theorem rewrite_within_tolerance (rho delta : Real → Real) (x : Nat → Ball) (exactX : Env Real)
    (hr : ∀ z, |rho z - z| ≤ delta z) (hx : ∀ i, (x i).encloses (exactX i))
    (e f : Expr) (he : Expr.eval exactX e = Expr.eval exactX f) (tol : Real)
    (ht : (ballEval rho delta x e).radius + (ballEval rho delta x f).radius ≤ tol) :
    |(ballEval rho delta x e).value - (ballEval rho delta x f).value| ≤ tol :=
  (equivalent_rewrite_error rho delta x exactX hr hx e f he).trans ht

end AxiomADResearch
