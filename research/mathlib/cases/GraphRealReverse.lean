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

private theorem weighted_derivative (f : Nat → Real → Real) (d : Env Real)
    (w : Row Real) (h : ∀ i, HasDerivAt (f i) (d i) 0) :
    HasDerivAt (fun t : Real => Row.apply (fun i => f i t) w) (Row.apply d w) 0 := by
  induction w with
  | nil => simpa [Row.apply] using (hasDerivAt_const (0 : Real) (0 : Real))
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    simpa [Row.apply] using ((h i).const_mul c).fun_add ih

/-- Each adjoint from the actual array sweep is a classical coordinate derivative
of the weighted graph outputs (including repeated seed indices). -/
theorem graph_workspace_real_reverse (g : Graph) (a : Array Real) (w : Row Real)
    (hg : g.valid = true) (ha : a.size = g.registerCount)
    (hw : Dense.boundedRow w a.size) (j : Nat) :
    HasDerivAt (fun t : Real => Row.apply (Program.eval g.instructions.toList
      (fun i => Dense.read a i + t * Dense.delta j i)) w)
      (Dense.read (g.vjpWorkspace a w).2 j) 0 := by
  rw [Graph.vjpWorkspace_sound g a w hg ha hw j]
  apply weighted_derivative
  intro k
  have he : (fun t : Real => Program.eval g.instructions.toList
      (fun i => Dense.read a i + t * Dense.delta j i) k) =
      (fun t : Real => Expr.eval (fun i => Dense.read a i + t * Dense.delta j i)
        (Program.symbolic g.instructions.toList Expr.input k)) := by
    funext t
    exact (congrFun (Program.eval_symbolic g.instructions.toList Expr.input
      (fun i => Dense.read a i + t * Dense.delta j i)) k).symm
  change HasDerivAt (fun t : Real => Program.eval g.instructions.toList
      (fun i => Dense.read a i + t * Dense.delta j i) k) _ 0
  rw [he]
  exact polynomial_jet_real _ _ _

end AxiomADResearch
