import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace AxiomADResearch

open scoped BigOperators

def matrixShape {I J : Type} [Fintype I] [Fintype J] (_a : I → J → Real) : Nat × Nat :=
  (Fintype.card I, Fintype.card J)

theorem shape_values_independent {I J : Type} [Fintype I] [Fintype J]
    (a b : I → J → Real) : matrixShape a = matrixShape b := rfl

theorem shape_append_rows {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (a : I → K → Real) (b : J → K → Real) :
    matrixShape (Sum.elim a b) = (Fintype.card I + Fintype.card J, Fintype.card K) := by
  simp [matrixShape]

theorem shape_append_cols {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (a : K → I → Real) (b : K → J → Real) :
    matrixShape (fun k => Sum.elim (a k) (b k)) =
      (Fintype.card K, Fintype.card I + Fintype.card J) := by
  simp [matrixShape]

theorem shape_flat_size {I J : Type} [Fintype I] [Fintype J] (a : I → J → Real) :
    Fintype.card (I × J) = (matrixShape a).1 * (matrixShape a).2 := by
  simp [matrixShape]

theorem shape_reshape_size {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (e : I × J ≃ K × L) :
    Fintype.card I * Fintype.card J = Fintype.card K * Fintype.card L := by
  simpa only [Fintype.card_prod] using Fintype.card_congr e

end AxiomADResearch
