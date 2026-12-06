import AxiomAD.Expr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch

/-- Import compatibility check; not a bridge to real Fréchet derivatives. -/
theorem core_import_compatible (e : AxiomAD.Expr) (x v : AxiomAD.Env Rat) :
    (AxiomAD.Expr.jet x v e).1 = AxiomAD.Expr.eval x e :=
  AxiomAD.Expr.jet_primal e x v

end AxiomADResearch
