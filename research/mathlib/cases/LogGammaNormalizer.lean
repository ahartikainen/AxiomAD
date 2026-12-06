import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.Linarith

namespace AxiomADResearch

open scoped BigOperators

noncomputable def realDigamma (x : Real) : Real := deriv Real.Gamma x / Real.Gamma x

theorem log_gamma_classical_jvp (x : Real) (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (Real.Gamma t)) (realDigamma x) x := by
  have hdiff : DifferentiableAt Real Real.Gamma x := Real.differentiableAt_Gamma (fun m h => by
    have hm : 0 ≤ (m : Real) := Nat.cast_nonneg m
    linarith)
  exact hdiff.hasDerivAt.log (ne_of_gt (Real.Gamma_pos_of_pos hx))

theorem log_gamma_recurrence (x : Real) (hx : 0 < x) :
    Real.log (Real.Gamma (x+1)) = Real.log x + Real.log (Real.Gamma x) := by
  rw [Real.Gamma_add_one (ne_of_gt hx), Real.log_mul (ne_of_gt hx) (ne_of_gt (Real.Gamma_pos_of_pos hx))]

private theorem log_gamma_curve (f : Real → Real) (df x : Real)
    (hf : HasDerivAt f df x) (hp : 0 < f x) :
    HasDerivAt (fun t => Real.log (Real.Gamma (f t))) (realDigamma (f x) * df) x :=
  (log_gamma_classical_jvp (f x) hp).comp x hf

theorem log_beta_normalizer_jvp (a b : Real → Real) (da db x : Real)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hpa : 0 < a x) (hpb : 0 < b x) :
    HasDerivAt (fun t => Real.log (Real.Gamma (a t)) + Real.log (Real.Gamma (b t)) -
      Real.log (Real.Gamma (a t + b t)))
      (realDigamma (a x) * da + realDigamma (b x) * db - realDigamma (a x + b x) * (da + db)) x := by
  have hab : HasDerivAt (fun t => a t + b t) (da + db) x := ha.fun_add hb
  have h1 : HasDerivAt (fun t => Real.log (Real.Gamma (a t))) (realDigamma (a x) * da) x :=
    (log_gamma_classical_jvp (a x) hpa).comp x ha
  have h2 : HasDerivAt (fun t => Real.log (Real.Gamma (b t))) (realDigamma (b x) * db) x :=
    (log_gamma_classical_jvp (b x) hpb).comp x hb
  have hp : 0 < (fun t => a t + b t) x := add_pos hpa hpb
  have h3 := log_gamma_curve (fun t => a t + b t) (da + db) x hab hp
  exact (h1.fun_add h2).fun_sub h3

end AxiomADResearch
