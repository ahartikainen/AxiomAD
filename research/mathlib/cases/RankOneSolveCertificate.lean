import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- A rank-one updated solve reuses solutions to the original matrix.
The low-dimensional denominator is explicit; uniqueness is not assumed. -/
theorem rank_one_solve_certificate {I : Type} [Fintype I]
    (A : Matrix I I Real) (b u v y q : I → Real)
    (hy : A.mulVec y = b) (hq : A.mulVec q = u)
    (hn : 1 + dotProduct v q ≠ 0) :
    (A + Matrix.vecMulVec u v).mulVec
      (fun i => y i - (dotProduct v y / (1 + dotProduct v q)) * q i) = b := by
  let c := dotProduct v y / (1 + dotProduct v q)
  have hc : c * (1 + dotProduct v q) = dotProduct v y :=
    div_mul_cancel₀ _ hn
  have ha (i : I) : A.mulVec (fun j => y j - c * q j) i = b i - c * u i := by
    calc
      _ = (∑ j : I, A i j * y j) - c * (∑ j : I, A i j * q j) := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        change A.mulVec y i - c * A.mulVec q i = _
        rw [hy, hq]
  have hv : dotProduct v (fun j => y j - c * q j) = dotProduct v y - c * dotProduct v q := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  funext i
  change (A + Matrix.vecMulVec u v).mulVec (fun j => y j - c * q j) i = b i
  rw [Matrix.add_mulVec]
  change A.mulVec (fun j => y j - c * q j) i +
    (∑ j : I, (u i * v j) * (y j - c * q j)) = b i
  rw [ha]
  have hu : (∑ j : I, (u i * v j) * (y j - c * q j)) =
      u i * dotProduct v (fun j => y j - c * q j) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hu, hv, ← hc]
  ring

end AxiomADResearch
