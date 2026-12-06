import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul

namespace AxiomADResearch

open scoped BigOperators

def appendRows {I J K : Type} (a : I → K → Real) (b : J → K → Real) :
    I ⊕ J → K → Real := Sum.elim a b

theorem append_split_left {I J K : Type} (a : I → K → Real) (b : J → K → Real) :
    (fun i k => appendRows a b (.inl i) k) = a := rfl

theorem append_split_right {I J K : Type} (a : I → K → Real) (b : J → K → Real) :
    (fun j k => appendRows a b (.inr j) k) = b := rfl

theorem append_row_adjoint {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (a : I → K → Real) (b : J → K → Real) (w : I ⊕ J → K → Real) :
    (∑ i : I ⊕ J, ∑ k : K, w i k * appendRows a b i k) =
      (∑ i : I, ∑ k : K, w (.inl i) k * a i k) +
      (∑ j : J, ∑ k : K, w (.inr j) k * b j k) := by
  rw [Fintype.sum_sum_type]
  rfl

theorem append_col_adjoint {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (a : K → I → Real) (b : K → J → Real) (w : K → I ⊕ J → Real) :
    (∑ k : K, ∑ i : I ⊕ J, w k i * Sum.elim (a k) (b k) i) =
      (∑ k : K, ∑ i : I, w k (.inl i) * a k i) +
      (∑ k : K, ∑ j : J, w k (.inr j) * b k j) := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]

end AxiomADResearch
