import AxiomAD.Expr

/-! Independent polynomial-in-one-variable semantics. The full coefficient
list is useful as a reference oracle for arbitrary-order directional AD.
It is not the intended high-order production algorithm. -/
namespace AxiomAD

abbrev Poly1 (R : Type) := List R

namespace Poly1
variable {R : Type} [Lean.Grind.CommRing R]

def eval (t : R) : Poly1 R → R
  | [] => 0
  | c :: cs => c + t * eval t cs

def add : Poly1 R → Poly1 R → Poly1 R
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: add as bs

def scale (a : R) : Poly1 R → Poly1 R
  | [] => []
  | c :: cs => a*c :: scale a cs

def shift : Poly1 R → Poly1 R
  | [] => []
  | c :: cs => 0 :: c :: cs

def mul : Poly1 R → Poly1 R → Poly1 R
  | [], _ => []
  | a :: as, b => add (scale a b) (shift (mul as b))

def c0 : Poly1 R → R
  | [] => 0
  | c :: _ => c

def c1 : Poly1 R → R
  | [] => 0
  | _ :: cs => c0 cs

theorem eval_add (a b : Poly1 R) (t : R) : eval t (add a b) = eval t a + eval t b := by
  induction a generalizing b with
  | nil => simp [add, eval]; grind
  | cons c cs ih => cases b <;> simp [add, eval, ih] <;> grind

theorem eval_scale (a : R) (p : Poly1 R) (t : R) : eval t (scale a p) = a * eval t p := by
  induction p <;> simp_all [scale, eval] <;> grind

theorem eval_shift (p : Poly1 R) (t : R) : eval t (shift p) = t * eval t p := by
  cases p <;> simp [shift, eval] <;> grind

theorem eval_mul (a b : Poly1 R) (t : R) : eval t (mul a b) = eval t a * eval t b := by
  induction a with
  | nil => simp [mul, eval]; grind
  | cons c cs ih => simp [mul, eval_add, eval_scale, eval_shift, eval, ih]; grind

theorem c0_add (a b : Poly1 R) : c0 (add a b) = c0 a + c0 b := by
  cases a <;> cases b <;> simp [add, c0] <;> grind

theorem c1_add (a b : Poly1 R) : c1 (add a b) = c1 a + c1 b := by
  cases a <;> cases b <;> simp [add, c1, c0_add] <;> grind

theorem c0_scale (a : R) (p : Poly1 R) : c0 (scale a p) = a * c0 p := by
  cases p <;> simp [scale, c0] <;> grind

theorem c1_scale (a : R) (p : Poly1 R) : c1 (scale a p) = a * c1 p := by
  cases p <;> simp [scale, c1, c0_scale] <;> grind

theorem c0_shift (p : Poly1 R) : c0 (shift p) = 0 := by cases p <;> rfl

theorem c1_shift (p : Poly1 R) : c1 (shift p) = c0 p := by cases p <;> rfl

theorem c0_mul (a b : Poly1 R) : c0 (mul a b) = c0 a * c0 b := by
  cases a with
  | nil => simp [mul, c0]; grind
  | cons c cs =>
    rw [mul, c0_add, c0_scale, c0_shift]
    change c * c0 b + 0 = c * c0 b
    grind

theorem c1_mul (a b : Poly1 R) : c1 (mul a b) = c1 a * c0 b + c0 a * c1 b := by
  cases a with
  | nil => simp [mul, c0, c1]; grind
  | cons c cs =>
    rw [mul, c1_add, c1_scale, c1_shift, c0_mul]
    change c * c1 b + c0 cs * c0 b = c0 cs * c0 b + c * c1 b
    grind

/-- Coefficients above degree k can be discarded after coefficient production.
The current implementation computes all coefficients before truncation. -/
def truncate (k : Nat) (p : Poly1 R) : Poly1 R := p.take (k+1)

end Poly1

namespace Expr
variable {R : Type} [Lean.Grind.CommRing R]

/-- Lift the model to the line x + t v, exactly, in polynomial coordinates. -/
def taylor (x v : Env R) : Expr → Poly1 R
  | .lit c => [eval x (.lit c)]
  | .input i => [x i,v i]
  | .add a b => Poly1.add (taylor x v a) (taylor x v b)
  | .mul a b => Poly1.mul (taylor x v a) (taylor x v b)
  | .neg a => Poly1.scale (-1) (taylor x v a)

theorem taylor_eval (e : Expr) (x v : Env R) (t : R) :
    Poly1.eval t (taylor x v e) = eval (fun i => x i + t*v i) e := by
  induction e with
  | lit c => simp [taylor, Poly1.eval, eval]; grind
  | input i => simp [taylor, Poly1.eval, eval]; grind
  | add a b ha hb => rw [taylor, Poly1.eval_add, ha, hb]; rfl
  | mul a b ha hb => rw [taylor, Poly1.eval_mul, ha, hb]; rfl
  | neg a ha => rw [taylor, Poly1.eval_scale, ha]; simp [eval]; grind

theorem taylor_c0 (e : Expr) (x v : Env R) : Poly1.c0 (taylor x v e) = eval x e := by
  induction e with
  | lit c => rfl
  | input i => rfl
  | add a b ha hb => rw [taylor, Poly1.c0_add, ha, hb]; rfl
  | mul a b ha hb => rw [taylor, Poly1.c0_mul, ha, hb]; rfl
  | neg a ha => rw [taylor, Poly1.c0_scale, ha]; simp [eval]; grind

/-- The forward AD tangent is precisely the linear coefficient of an exact
polynomial identity, not merely a remainder chosen separately for each t. -/
theorem taylor_c1 (e : Expr) (x v : Env R) :
    Poly1.c1 (taylor x v e) = (jet x v e).2 := by
  induction e with
  | lit c => rfl
  | input i => rfl
  | add a b ha hb => rw [taylor, Poly1.c1_add, ha, hb]; rfl
  | mul a b ha hb =>
    rw [taylor, Poly1.c1_mul, ha, hb, taylor_c0, taylor_c0]
    simp [jet, jet_primal]
  | neg a ha => rw [taylor, Poly1.c1_scale, ha]; simp [jet]; grind

end Expr
end AxiomAD
