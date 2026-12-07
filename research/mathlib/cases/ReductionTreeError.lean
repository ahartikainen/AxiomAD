import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

namespace AxiomADResearch.ReductionTreeError

/-- A reduction schedule with explicit leaves. Include an initial zero as
    a leaf when modeling a serial left fold. Empty shards can use a zero leaf. -/
inductive Tree (I : Type) where
  | leaf : I → Tree I
  | fork : Tree I → Tree I → Tree I

def Tree.leaves : Tree I → List I
  | .leaf i => [i]
  | .fork a b => a.leaves ++ b.leaves

def exactSum {K : Type} [Add K] (f : I → K) : Tree I → K
  | .leaf i => f i
  | .fork a b => exactSum f a + exactSum f b

theorem exact_sum_leaves {K : Type} [AddCommMonoid K] (f : I → K) (t : Tree I) :
    exactSum f t = (t.leaves.map f).sum := by
  induction t with
  | leaf i => simp [exactSum, Tree.leaves]
  | fork a b ha hb => simp [exactSum, Tree.leaves, ha, hb]

/-- Complete multiset equality (not merely equal leaf counts) prevents
    duplicating or dropping observations under reordering or sharding. -/
theorem same_leaves {K : Type} [AddCommMonoid K] (f : I → K) (a b : Tree I)
    (h : a.leaves.Perm b.leaves) : exactSum f a = exactSum f b := by
  rw [exact_sum_leaves, exact_sum_leaves]
  exact (h.map f).sum_eq

/-- Model rounding on each addition. Leaf values may themselves be rounded
    kernel values, gradient components, or HVP components. -/
noncomputable def roundedSum (rho : ℝ → ℝ) (f : I → ℝ) : Tree I → ℝ
  | .leaf i => f i
  | .fork a b => rho (roundedSum rho f a + roundedSum rho f b)

/-- A posteriori error bound: local rounding bound evaluated on the actual
    rounded operands, plus all descendant and leaf error bounds. -/
noncomputable def budget (rho delta : ℝ → ℝ) (f e : I → ℝ) : Tree I → ℝ
  | .leaf i => e i
  | .fork a b => delta (roundedSum rho f a + roundedSum rho f b) +
      (budget rho delta f e a + budget rho delta f e b)

theorem error_bound (rho delta : ℝ → ℝ) (f exact e : I → ℝ) (t : Tree I)
    (hround : ∀ x, |rho x-x| ≤ delta x) (hLeaf : ∀ i, |f i-exact i| ≤ e i) :
    |roundedSum rho f t-exactSum exact t| ≤ budget rho delta f e t := by
  induction t with
  | leaf i => exact hLeaf i
  | fork a b ha hb =>
    simp only [roundedSum, exactSum, budget]
    calc
      _ ≤ |rho (roundedSum rho f a+roundedSum rho f b) -
          (roundedSum rho f a+roundedSum rho f b)| +
          |(roundedSum rho f a+roundedSum rho f b)-(exactSum exact a+exactSum exact b)| :=
        abs_sub_le _ _ _
      _ ≤ _ := by
        apply add_le_add (hround _)
        rw [show (roundedSum rho f a+roundedSum rho f b)-(exactSum exact a+exactSum exact b) =
          (roundedSum rho f a-exactSum exact a)+(roundedSum rho f b-exactSum exact b) by ring]
        exact (abs_add_le _ _).trans (add_le_add ha hb)

/-- Two eligible schedules may disagree in binary64, even with exact
    multiset equivalence. Given sound local contracts, bound their difference. -/
theorem schedule_difference (rho tau delta eta : ℝ → ℝ) (f g exact e d : I → ℝ)
    (a b : Tree I) (h : a.leaves.Perm b.leaves)
    (hr : ∀ x, |rho x-x| ≤ delta x) (ht : ∀ x, |tau x-x| ≤ eta x)
    (hf : ∀ i, |f i-exact i| ≤ e i) (hg : ∀ i, |g i-exact i| ≤ d i) :
    |roundedSum rho f a-roundedSum tau g b| ≤
      budget rho delta f e a + budget tau eta g d b := by
  have ha := error_bound rho delta f exact e a hr hf
  have hb := error_bound tau eta g exact d b ht hg
  rw [← same_leaves exact a b h] at hb
  calc
    _ ≤ |roundedSum rho f a-exactSum exact a| + |exactSum exact a-roundedSum tau g b| :=
      abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm (exactSum exact a)]; exact add_le_add ha hb

/-- Shard assignment is a total function: every observation has one owner.
    Recombining all owners preserves a finite sum (also for vector-valued
    scores via pointwise addition). -/
theorem shard_partition {K : Type} [AddCommMonoid K] (owner : Fin n → Fin k) (f : Fin n → K) :
    (∑ j, ∑ i ∈ Finset.univ.filter (fun i => owner i = j), f i) = ∑ i, f i := by
  exact Finset.sum_fiberwise Finset.univ owner f

end AxiomADResearch.ReductionTreeError
