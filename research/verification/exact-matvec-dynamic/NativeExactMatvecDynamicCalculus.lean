import NativeExactMatvecHvpCalculus

/-! Differentiated pullback with a changing cotangent. The seed at each point is
    held fixed in the local partial derivative, then differentiated along the
    outer path. This is not the derivative of an objective treating v as a
    further active argument in the inner partial. -/
namespace AxiomADResearch.NativeExactMatvecDynamicCalculus
open NativeExactMatvecPullbackCalculus NativeExactMatvecHvpCalculus
open scoped BigOperators
set_option autoImplicit false

theorem line_derivative (x d t : ℝ) : HasDerivAt (fun s : ℝ => x+s*d) d t := by
  simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const d).const_add x)

noncomputable def tangentX {m n : Nat} (a da : Fin m → Fin n → ℝ) (v dv : Fin m → ℝ) (c : Fin n) : ℝ :=
  ∑ r, (da r c*v r+a r c*dv r)

noncomputable def tangentA {m n : Nat} (x dx : Fin n → ℝ) (v dv : Fin m → ℝ) (r : Fin m) (c : Fin n) : ℝ :=
  dx c*v r+x c*dv r

/-- The cotangent may come from any differentiable downstream computation. -/
theorem column_curve {m n : Nat} (a da : Fin m → Fin n → ℝ) (x dx : Fin n → ℝ)
    (v : ℝ → Fin m → ℝ) (dv : Fin m → ℝ) (c : Fin n)
    (hv : ∀ r, HasDerivAt (fun t => v t r) (dv r) 0) :
    HasDerivAt (fun t : ℝ => partialX (fun i j => a i j+t*da i j) (fun j => x j+t*dx j) (v t) c)
      (tangentX a da (v 0) dv c) 0 := by
  have h (r : Fin m) := (line_derivative (a r c) (da r c) 0).fun_mul (hv r)
  simpa [partial_x_eq,gradX,tangentX] using
    HasDerivAt.fun_sum (u:=Finset.univ) (fun r _ => h r)

theorem matrix_curve {m n : Nat} (a da : Fin m → Fin n → ℝ) (x dx : Fin n → ℝ)
    (v : ℝ → Fin m → ℝ) (dv : Fin m → ℝ) (r : Fin m) (c : Fin n)
    (hv : HasDerivAt (fun t => v t r) (dv r) 0) :
    HasDerivAt (fun t : ℝ => partialA (fun i j => a i j+t*da i j) (fun j => x j+t*dx j) (v t) r c)
      (tangentA x dx (v 0) dv r c) 0 := by
  simpa [partial_a_eq,gradA,tangentA] using
    (line_derivative (x c) (dx c) 0).fun_mul hv

theorem column_line {m n : Nat} (a da : Fin m → Fin n → ℝ) (x dx : Fin n → ℝ)
    (v dv : Fin m → ℝ) (c : Fin n) :
    HasDerivAt (fun t : ℝ => partialX (fun i j => a i j+t*da i j) (fun j => x j+t*dx j) (fun i => v i+t*dv i) c)
      (tangentX a da v dv c) 0 := by
  simpa using column_curve a da x dx (fun t i => v i+t*dv i) dv c
    (fun r => line_derivative (v r) (dv r) 0)

theorem matrix_line {m n : Nat} (a da : Fin m → Fin n → ℝ) (x dx : Fin n → ℝ)
    (v dv : Fin m → ℝ) (r : Fin m) (c : Fin n) :
    HasDerivAt (fun t : ℝ => partialA (fun i j => a i j+t*da i j) (fun j => x j+t*dx j) (fun i => v i+t*dv i) r c)
      (tangentA x dx v dv r c) 0 := by
  simpa using matrix_curve a da x dx (fun t i => v i+t*dv i) dv r c
    (line_derivative (v r) (dv r) 0)

theorem tangent_x_split {m n : Nat} (a da : Fin m → Fin n → ℝ) (v dv : Fin m → ℝ) (c : Fin n) :
    tangentX a da v dv c=gradX da v c+gradX a dv c := by
  simp [tangentX,gradX,Finset.sum_add_distrib]

theorem tangent_a_split {m n : Nat} (x dx : Fin n → ℝ) (v dv : Fin m → ℝ) (r : Fin m) (c : Fin n) :
    tangentA x dx v dv r c=gradA dx v r c+gradA x dv r c := rfl

end AxiomADResearch.NativeExactMatvecDynamicCalculus
