import AxiomAD.Expr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace AxiomADResearch

/-- Bridge the actual existing polynomial jet to Mathlib classical calculus. -/
theorem polynomial_jet_real (e : AxiomAD.Expr) (x v : AxiomAD.Env Real) :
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

end AxiomADResearch
