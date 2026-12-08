import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch.BulkVectorContracts
open scoped BigOperators

variable {n m : Nat}

def dot {K : Type} [Field K] (x y : Fin n → K) : K := ∑ i, x i * y i

def matvec {K : Type} [Field K] (A : Fin m → Fin n → K) (x : Fin n → K) : Fin m → K :=
  fun i => dot (A i) x

def transpose {K : Type} [Field K] (A : Fin m → Fin n → K) (w : Fin m → K) : Fin n → K :=
  fun j => ∑ i, w i * A i j

/-- Row-major addressing matches the native fixed matrix data layout. -/
theorem matrix_address_bound (i : Fin m) (j : Fin n) : i.val*n+j.val < m*n := by
  calc
    i.val*n+j.val < i.val*n+n := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*n := by ring
    _ ≤ m*n := Nat.mul_le_mul_right _ i.isLt

/-- A fixed matrix pullback is the transpose of its tangent map. -/
theorem matvec_pair {K : Type} [Field K] (A : Fin m → Fin n → K) (dx : Fin n → K)
    (w : Fin m → K) : dot w (matvec A dx) = dot (transpose A w) dx := by
  simp only [dot, matvec, transpose, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem add_pair {K : Type} [Field K] (dx dy w : Fin n → K) :
    dot w (fun i => dx i + dy i) = dot w dx + dot w dy := by
  simp [dot,mul_add,Finset.sum_add_distrib]

theorem sub_pair {K : Type} [Field K] (dx dy w : Fin n → K) :
    dot w (fun i => dx i - dy i) = dot w dx - dot w dy := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

theorem mul_pair {K : Type} [Field K] (x y dx dy w : Fin n → K) :
    dot w (fun i => dx i*y i+x i*dy i) =
      dot (fun i => w i*y i) dx + dot (fun i => w i*x i) dy := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Scalar-vector scaling sends one reduced score to the scalar and one
    lane-wise score to the vector, including a scalar alias when n=1. -/
theorem scale_pair {K : Type} [Field K] (s ds : K) (x dx w : Fin n → K) :
    dot w (fun i => ds*x i+s*dx i) = dot w x*ds+dot (fun i => w i*s) dx := by
  unfold dot
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_pair {K : Type} [Field K] (dx : Fin n → K) (w : K) :
    w*(∑ i,dx i) = dot (fun _ => w) dx := by simp [dot,Finset.mul_sum]

noncomputable def norm (x : Fin n → ℝ) : ℝ := -(1/2)*dot x x

theorem norm_deriv (x : Fin n → ℝ → ℝ) (dx : Fin n → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (x i) (dx i) t) :
    HasDerivAt (fun z => norm (fun i => x i z)) (dot (fun i => -x i t) dx) t := by
  unfold norm dot
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hx i).mul (hx i))
  apply (h.const_mul (-(1/2))).congr_deriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Each row's actual real derivative, independent of the order of finite
    machine reductions. -/
theorem matvec_deriv (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ → ℝ)
    (dx : Fin n → ℝ) (t : ℝ) (hx : ∀ j, HasDerivAt (x j) (dx j) t) (i : Fin m) :
    HasDerivAt (fun z => matvec A (fun j => x j z) i) (matvec A dx i) t := by
  unfold matvec dot
  exact HasDerivAt.fun_sum (fun j _ => (hx j).const_mul (A i j))

noncomputable def residual (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => matvec A x i-y i

noncomputable def normal (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  norm (residual A y x)

noncomputable def score (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  transpose A (fun i => -residual A y x i)

/-- Exact derivative of the fused fixed-scale kernel's stored local score. -/
theorem normal_deriv (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℝ → ℝ) (dx : Fin n → ℝ) (t : ℝ)
    (hx : ∀ j, HasDerivAt (x j) (dx j) t) :
    HasDerivAt (fun z => normal A y (fun j => x j z))
      (dot (score A y (fun j => x j t)) dx) t := by
  have h := norm_deriv (fun i z => residual A y (fun j => x j z) i) (matvec A dx) t
    (fun i => (matvec_deriv A x dx t hx i).sub_const (y i))
  exact h.congr_deriv (matvec_pair A dx _)

/-- Score tangent (the HVP for this likelihood): no Hessian matrix need be
    materialized. This is a mathematical contract for a future native HVP. -/
theorem normal_score_deriv (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℝ → ℝ) (dx : Fin n → ℝ) (t : ℝ)
    (hx : ∀ j, HasDerivAt (x j) (dx j) t) (j : Fin n) :
    HasDerivAt (fun z => score A y (fun k => x k z) j)
      (transpose A (fun i => -matvec A dx i) j) t := by
  unfold score transpose residual
  exact HasDerivAt.fun_sum (fun i _ =>
    ((matvec_deriv A x dx t hx i).sub_const (y i)).neg.mul_const (A i j))

end AxiomADResearch.BulkVectorContracts
