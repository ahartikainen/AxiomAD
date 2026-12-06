import AxiomAD.Runtime
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace AxiomADResearch

/-- Bridge the actual existing polynomial jet to Mathlib classical calculus. -/
private theorem polynomial_jet_real (e : AxiomAD.Expr) (x v : AxiomAD.Env Real) :
    HasDerivAt (fun t : Real => AxiomAD.Expr.eval (fun i => x i + t * v i) e)
      (AxiomAD.Expr.jet x v e).2 0 := by
  induction e with
  | lit c =>
    simpa [AxiomAD.Expr.eval, AxiomAD.Expr.jet] using
      (hasDerivAt_const (0 : Real) (AxiomAD.Expr.eval x (.lit c)))
  | input i =>
    simpa [AxiomAD.Expr.eval, AxiomAD.Expr.jet] using
      (((hasDerivAt_id (0 : Real)).mul_const (v i)).const_add (x i))
  | add a b ha hb =>
    simpa [AxiomAD.Expr.eval, AxiomAD.Expr.jet] using ha.fun_add hb
  | mul a b ha hb =>
    simpa [AxiomAD.Expr.eval, AxiomAD.Expr.jet, AxiomAD.Expr.jet_primal] using ha.fun_mul hb
  | neg a ha =>
    simpa [AxiomAD.Expr.eval, AxiomAD.Expr.jet] using ha.fun_neg


/-- Experimental expression language with domain-guarded transcendental
primitives. This is intentionally not an extension of the production IR yet. -/
inductive SmoothExpr where
  | poly (e : AxiomAD.Expr)
  | add (a b : SmoothExpr)
  | mul (a b : SmoothExpr)
  | neg (a : SmoothExpr)
  | exp (a : SmoothExpr)
  | log (a : SmoothExpr)
  | inv (a : SmoothExpr)

namespace SmoothExpr

noncomputable def eval (x : AxiomAD.Env Real) : SmoothExpr → Real
  | .poly e => AxiomAD.Expr.eval x e
  | .add a b => eval x a + eval x b
  | .mul a b => eval x a * eval x b
  | .neg a => -eval x a
  | .exp a => Real.exp (eval x a)
  | .log a => Real.log (eval x a)
  | .inv a => (eval x a)⁻¹

noncomputable def jet (x v : AxiomAD.Env Real) : SmoothExpr → Real × Real
  | .poly e => AxiomAD.Expr.jet x v e
  | .add a b =>
    let p := jet x v a
    let q := jet x v b
    (p.1 + q.1, p.2 + q.2)
  | .mul a b =>
    let p := jet x v a
    let q := jet x v b
    (p.1 * q.1, p.2 * q.1 + p.1 * q.2)
  | .neg a =>
    let p := jet x v a
    (-p.1, -p.2)
  | .exp a =>
    let p := jet x v a
    let y := Real.exp p.1
    (y, y * p.2)
  | .log a =>
    let p := jet x v a
    (Real.log p.1, p.2 / p.1)
  | .inv a =>
    let p := jet x v a
    (p.1⁻¹, -p.2 / p.1^2)

def validAt (x : AxiomAD.Env Real) : SmoothExpr → Prop
  | .poly _ => True
  | .add a b | .mul a b => validAt x a ∧ validAt x b
  | .neg a | .exp a => validAt x a
  | .log a => validAt x a ∧ 0 < eval x a
  | .inv a => validAt x a ∧ eval x a ≠ 0

theorem jet_primal_real (e : SmoothExpr) (x v : AxiomAD.Env Real) :
    (jet x v e).1 = eval x e := by
  induction e <;> simp_all [jet, eval, AxiomAD.Expr.jet_primal]

theorem jet_classical (e : SmoothExpr) (x v : AxiomAD.Env Real) (h : validAt x e) :
    HasDerivAt (fun t : Real => eval (fun i => x i + t * v i) e) (jet x v e).2 0 := by
  induction e with
  | poly e => exact polynomial_jet_real e x v
  | add a b ha hb =>
    simpa [eval, jet] using (ha h.1).fun_add (hb h.2)
  | mul a b ha hb =>
    simpa [eval, jet, jet_primal_real] using (ha h.1).fun_mul (hb h.2)
  | neg a ha =>
    simpa [eval, jet] using (ha h).fun_neg
  | exp a ha =>
    simpa [eval, jet, jet_primal_real] using (ha h).exp
  | log a ha =>
    have hp : eval (fun i => x i + (0 : Real) * v i) a ≠ 0 := by
      simpa using ne_of_gt h.2
    simpa [eval, jet, jet_primal_real] using (ha h.1).log hp
  | inv a ha =>
    have hp : eval (fun i => x i + (0 : Real) * v i) a ≠ 0 := by
      simpa using h.2
    simpa [eval, jet, jet_primal_real] using (ha h.1).fun_inv hp

end SmoothExpr

end AxiomADResearch
