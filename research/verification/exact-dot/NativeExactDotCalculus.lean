import NativeExactSumCalculus

/-! Independent real dot product semantics, with both operands active. -/
namespace AxiomADResearch.NativeExactDotCalculus
open scoped BigOperators
set_option autoImplicit false

noncomputable def model {n : Nat} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i
noncomputable def tangent {n : Nat} (x y dx dy : Fin n → ℝ) : ℝ :=
  ∑ i, (dx i * y i + x i * dy i)

noncomputable def gradientLeft {n : Nat} (_ y : Fin n → ℝ) : Fin n → ℝ := y
noncomputable def gradientRight {n : Nat} (x _ : Fin n → ℝ) : Fin n → ℝ := x

/-- Chain rule along independent differentiable input curves. -/
theorem model_derivative {n : Nat} (x y : ℝ → Fin n → ℝ) (dx dy : Fin n → ℝ) (s : ℝ)
    (hx : ∀ i, HasDerivAt (fun t => x t i) (dx i) s)
    (hy : ∀ i, HasDerivAt (fun t => y t i) (dy i) s) :
    HasDerivAt (fun t => model (x t) (y t)) (tangent (x s) (y s) dx dy) s := by
  unfold model tangent
  exact HasDerivAt.fun_sum (fun i _ => (hx i).mul (hy i))

/-- Classical directional derivative at the base point. -/
theorem model_jvp {n : Nat} (x y dx dy : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => model (fun i => x i+t*dx i) (fun i => y i+t*dy i))
      (tangent x y dx dy) 0 := by
  have h := model_derivative (fun t i => x i+t*dx i) (fun t i => y i+t*dy i) dx dy 0
    (fun i => by simpa using ((hasDerivAt_id 0).mul_const (dx i)).const_add (x i))
    (fun i => by simpa using ((hasDerivAt_id 0).mul_const (dy i)).const_add (y i))
  simpa using h

theorem model_partial_left {n : Nat} (x y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => model (fun j => x j+t*(if j=i then 1 else 0)) y)
      (gradientLeft x y i) 0 := by
  classical
  simpa [tangent,gradientLeft,ite_mul] using model_jvp x y (fun j => if j=i then 1 else 0) (fun _ => 0)

theorem model_partial_right {n : Nat} (x y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => model x (fun j => y j+t*(if j=i then 1 else 0)))
      (gradientRight x y i) 0 := by
  classical
  simpa [tangent,gradientRight,mul_ite] using model_jvp x y (fun _ => 0) (fun j => if j=i then 1 else 0)

theorem model_hvp_left {n : Nat} (x y dx dy : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => gradientLeft (fun j => x j+t*dx j) (fun j => y j+t*dy j) i) (dy i) s := by
  simpa [gradientLeft] using ((hasDerivAt_id s).mul_const (dy i)).const_add (y i)

theorem model_hvp_right {n : Nat} (x y dx dy : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => gradientRight (fun j => x j+t*dx j) (fun j => y j+t*dy j) i) (dx i) s := by
  simpa [gradientRight] using ((hasDerivAt_id s).mul_const (dx i)).const_add (x i)

end AxiomADResearch.NativeExactDotCalculus
