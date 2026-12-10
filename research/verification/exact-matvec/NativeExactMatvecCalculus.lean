import NativeExactDotCalculus

/-! Independent real matrix-vector semantics: one vector shared by every row. -/
namespace AxiomADResearch.NativeExactMatvecCalculus
open scoped BigOperators
set_option autoImplicit false

noncomputable def model {m n : Nat} (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun r => ∑ c, a r c * x c

noncomputable def tangent {m n : Nat} (a da : Fin m → Fin n → ℝ) (x dx : Fin n → ℝ) : Fin m → ℝ :=
  fun r => ∑ c, (da r c * x c + a r c * dx c)

theorem model_row_derivative {m n : Nat} (a : ℝ → Fin m → Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (da : Fin m → Fin n → ℝ) (dx : Fin n → ℝ) (s : ℝ) (r : Fin m)
    (ha : ∀ c, HasDerivAt (fun t => a t r c) (da r c) s)
    (hx : ∀ c, HasDerivAt (fun t => x t c) (dx c) s) :
    HasDerivAt (fun t => model (a t) (x t) r) (tangent (a s) da (x s) dx r) s := by
  exact NativeExactDotCalculus.model_derivative (fun t => a t r) x (da r) dx s ha hx

theorem model_row_jvp {m n : Nat} (a da : Fin m → Fin n → ℝ) (x dx : Fin n → ℝ) (r : Fin m) :
    HasDerivAt (fun t : ℝ => model (fun i j => a i j+t*da i j) (fun j => x j+t*dx j) r)
      (tangent a da x dx r) 0 := by
  exact NativeExactDotCalculus.model_jvp (a r) x (da r) dx

end AxiomADResearch.NativeExactMatvecCalculus
