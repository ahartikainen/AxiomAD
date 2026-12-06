import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch

open scoped BigOperators

private noncomputable def zsum {I : Type} (s : Finset I) (a v : I → Real) (t : Real) : Real :=
  ∑ i ∈ s, Real.exp (a i + t * v i)
private noncomputable def zfirst {I : Type} (s : Finset I) (a v : I → Real) (t : Real) : Real :=
  ∑ i ∈ s, Real.exp (a i + t * v i) * v i
private noncomputable def zsecond {I : Type} (s : Finset I) (a v : I → Real) (t : Real) : Real :=
  ∑ i ∈ s, Real.exp (a i + t * v i) * (v i)^2

private theorem zsum_pos {I : Type} (s : Finset I) (a v : I → Real) (t : Real) (hs : s.Nonempty) :
    0 < zsum s a v t := Finset.sum_pos (fun _ _ => Real.exp_pos _) hs

private theorem zsum_derivative {I : Type} (s : Finset I) (a v : I → Real) (t : Real) :
    HasDerivAt (zsum s a v) (zfirst s a v t) t := by
  unfold zsum zfirst
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [id_eq, one_mul] using (((hasDerivAt_id t).mul_const (v i)).const_add (a i)).exp

private theorem zfirst_derivative {I : Type} (s : Finset I) (a v : I → Real) (t : Real) :
    HasDerivAt (zfirst s a v) (zsecond s a v t) t := by
  unfold zfirst zsecond
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((((hasDerivAt_id t).mul_const (v i)).const_add (a i)).exp).mul_const (v i)
  apply h.congr_deriv
  simp only [id_eq, one_mul]
  ring

theorem logsumexp_line_derivative {I : Type} (s : Finset I) (a v : I → Real) (t : Real) (hs : s.Nonempty) :
    HasDerivAt (fun r => Real.log (zsum s a v r)) (zfirst s a v t / zsum s a v t) t :=
  (zsum_derivative s a v t).log (ne_of_gt (zsum_pos s a v t hs))

theorem logsumexp_line_second_derivative {I : Type} (s : Finset I) (a v : I → Real) (t : Real) (hs : s.Nonempty) :
    HasDerivAt (deriv (fun r => Real.log (zsum s a v r)))
      (zsecond s a v t / zsum s a v t - (zfirst s a v t / zsum s a v t)^2) t := by
  have hf : deriv (fun r => Real.log (zsum s a v r)) = (fun r => zfirst s a v r / zsum s a v r) := by
    funext r
    exact (logsumexp_line_derivative s a v r hs).deriv
  rw [hf]
  have hn := ne_of_gt (zsum_pos s a v t hs)
  apply ((zfirst_derivative s a v t).fun_div (zsum_derivative s a v t) hn).congr_deriv
  field_simp [hn]

end AxiomADResearch
