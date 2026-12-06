import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Quotient rule gives a diagonal-minus-rank-one softmax JVP. The output
shares a single normalization and a single weighted tangent reduction. -/
theorem softmax_classical_jvp {I : Type} (s : Finset I)
    (f : I → Real → Real) (d : I → Real) (x : Real) (k : I)
    (hs : s.Nonempty) (hf : ∀ i, HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun t => Real.exp (f k t) / (∑ i ∈ s, Real.exp (f i t)))
      (Real.exp (f k x) / (∑ i ∈ s, Real.exp (f i x)) *
        (d k - (∑ i ∈ s, Real.exp (f i x) * d i) / (∑ i ∈ s, Real.exp (f i x)))) x := by
  have hsum : HasDerivAt (fun t => ∑ i ∈ s, Real.exp (f i t))
      (∑ i ∈ s, Real.exp (f i x) * d i) x :=
    HasDerivAt.fun_sum (fun i _ => (hf i).exp)
  have hp : 0 < ∑ i ∈ s, Real.exp (f i x) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (f i x)) hs
  apply ((hf k).exp.fun_div hsum (ne_of_gt hp)).congr_deriv
  field_simp [ne_of_gt hp]

end AxiomADResearch
