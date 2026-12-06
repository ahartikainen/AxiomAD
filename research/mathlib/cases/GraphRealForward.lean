import AxiomAD.Runtime
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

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


open AxiomAD

/-- The actual array JVP equals the directional derivative of graph evaluation. -/
theorem graph_workspace_real_forward (g : Graph) (a v : Array Real)
    (hg : g.valid = true) (ha : a.size = g.registerCount) (hv : v.size = a.size)
    (j : Nat) :
    HasDerivAt (fun t : Real => Program.eval g.instructions.toList
      (fun i => Dense.read a i + t * Dense.read v i) j)
      (Dense.read (g.jvpWorkspace a v).2 j) 0 := by
  have h := congrFun (Graph.jvpWorkspace_sound g a v hg ha hv) j
  rw [h]
  have he : (fun t : Real => Program.eval g.instructions.toList
      (fun i => Dense.read a i + t * Dense.read v i) j) =
      (fun t : Real => Expr.eval (fun i => Dense.read a i + t * Dense.read v i)
        (Program.symbolic g.instructions.toList Expr.input j)) := by
    funext t
    exact (congrFun (Program.eval_symbolic g.instructions.toList Expr.input
      (fun i => Dense.read a i + t * Dense.read v i)) j).symm
  rw [he]
  exact polynomial_jet_real _ _ _

end AxiomADResearch
