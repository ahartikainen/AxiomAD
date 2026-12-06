import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace AxiomADResearch

open scoped BigOperators

theorem pi_constant_jvp (x : Real) : HasDerivAt (fun _ : Real => Real.pi) 0 x :=
  hasDerivAt_const x Real.pi

def unaryPlus (v : Real) : Real := v

theorem unary_plus_identity_jvp (f : Real → Real) (d x : Real) (h : HasDerivAt f d x) :
    HasDerivAt (fun t => unaryPlus (f t)) d x := h

end AxiomADResearch
