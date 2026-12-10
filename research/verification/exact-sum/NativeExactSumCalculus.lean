import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin

/-! Independent real semantics for an ordered reduction with all lanes active.
The real model is a finite sum, not a call to a native primitive. -/
namespace AxiomADResearch.NativeExactSumCalculus
open scoped BigOperators
set_option autoImplicit false

noncomputable def model {n : Nat} (x : Fin n → ℝ) : ℝ := ∑ i, x i

noncomputable def gradient {n : Nat} (_ : Fin n → ℝ) : Fin n → ℝ := fun _ => 1

noncomputable def hvp {n : Nat} (_ _ : Fin n → ℝ) : Fin n → ℝ := fun _ => 0

/-- The derivative of the mathematical sum along any differentiable curve. -/
theorem model_derivative {n : Nat} (x : ℝ → Fin n → ℝ) (d : Fin n → ℝ) (s : ℝ)
    (hx : ∀ i, HasDerivAt (fun t => x t i) (d i) s) :
    HasDerivAt (fun t => model (x t)) (model d) s := by
  unfold model
  exact HasDerivAt.fun_sum (fun i _ => hx i)

/-- The exact forward directional derivative is the sum of input directions. -/
theorem model_jvp {n : Nat} (x d : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => model (fun i => x i+t*d i)) (model d) s := by
  apply model_derivative
  intro i
  simpa using ((hasDerivAt_id s).mul_const (d i)).const_add (x i)

/-- The exact gradient is one on each input coordinate. -/
theorem model_partial {n : Nat} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => model (fun j => x j + t*(if j=i then 1 else 0)))
      (gradient x i) 0 := by
  classical
  simpa [model,gradient] using model_jvp x (fun j => if j=i then 1 else 0) 0

/-- Differentiating each gradient coordinate along any direction gives zero. -/
theorem model_hvp {n : Nat} (x d : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => gradient (fun j => x j+t*d j) i) (hvp x d i) s := by
  simpa [gradient,hvp] using hasDerivAt_const s (1:ℝ)

end AxiomADResearch.NativeExactSumCalculus
