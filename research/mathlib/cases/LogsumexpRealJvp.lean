import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch

open scoped BigOperators

/-- Classical derivative of a nonempty finite log-sum-exp along arbitrary
input curves. The common exponential sum is shared by all coefficients. -/
theorem logsumexp_classical_jvp {I : Type} (s : Finset I)
    (f : I → Real → Real) (d : I → Real) (x : Real) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun t => Real.log (∑ i ∈ s, Real.exp (f i t)))
      ((∑ i ∈ s, Real.exp (f i x) * d i) / (∑ i ∈ s, Real.exp (f i x))) x := by
  have hsum : HasDerivAt (fun t => ∑ i ∈ s, Real.exp (f i t))
      (∑ i ∈ s, Real.exp (f i x) * d i) x :=
    HasDerivAt.fun_sum (fun i hi => (hf i hi).exp)
  have hp : 0 < ∑ i ∈ s, Real.exp (f i x) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (f i x)) hs
  exact hsum.log (ne_of_gt hp)

end AxiomADResearch
