import NativeExactMatvecPullbackCalculus

/-! Independent second-order semantics of the fixed-seed scalar objective.
    The HVP is the directional derivative of actual classical partials,
    not merely a derivative of a separately postulated gradient formula. -/
namespace AxiomADResearch.NativeExactMatvecHvpCalculus
open NativeExactMatvecPullbackCalculus
open scoped BigOperators
set_option autoImplicit false

noncomputable def partialX {m n : Nat} (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (v : Fin m → ℝ) (c : Fin n) : ℝ :=
  deriv (fun s : ℝ => objective a (fun j => x j+s*(if j=c then 1 else 0)) v) 0

noncomputable def partialA {m n : Nat} (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (v : Fin m → ℝ) (r : Fin m) (c : Fin n) : ℝ :=
  deriv (fun s : ℝ => objective (fun i j => a i j+s*(if i=r ∧ j=c then 1 else 0)) x v) 0

theorem partial_x_eq {m n : Nat} (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (v : Fin m → ℝ) (c : Fin n) : partialX a x v c = gradX a v c :=
  (objective_partial_x a x v c).deriv

theorem partial_a_eq {m n : Nat} (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (v : Fin m → ℝ) (r : Fin m) (c : Fin n) : partialA a x v r c = gradA x v r c :=
  (objective_partial_a a x v r c).deriv

/-- The shared-vector HVP is dA^T v, independent of the vector direction. -/
theorem objective_hvp_x {m n : Nat} (a da : Fin m → Fin n → ℝ) (x dx : Fin n → ℝ)
    (v : Fin m → ℝ) (c : Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => partialX (fun i j => a i j+t*da i j) (fun j => x j+t*dx j) v c)
      (gradX da v c) s := by
  have h (r : Fin m) := (((hasDerivAt_id s).mul_const (da r c)).const_add (a r c)).mul_const (v r)
  simpa only [partial_x_eq,gradX,id_eq,one_mul] using HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => h r)

/-- The matrix HVP is v dx^T, independent of the matrix direction. -/
theorem objective_hvp_a {m n : Nat} (a da : Fin m → Fin n → ℝ) (x dx : Fin n → ℝ)
    (v : Fin m → ℝ) (r : Fin m) (c : Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => partialA (fun i j => a i j+t*da i j) (fun j => x j+t*dx j) v r c)
      (gradA dx v r c) s := by
  simpa only [partial_a_eq,gradA,id_eq,one_mul] using (((hasDerivAt_id s).mul_const (dx c)).const_add (x c)).mul_const (v r)

/-- Symmetry of the coordinate HVP bilinear form, including shared inputs. -/
theorem hvp_symmetric {m n : Nat} (da ea : Fin m → Fin n → ℝ) (dx ex : Fin n → ℝ)
    (v : Fin m → ℝ) :
    (∑ r, ∑ c, gradA dx v r c * ea r c) + ∑ c, gradX da v c * ex c =
    (∑ r, ∑ c, gradA ex v r c * da r c) + ∑ c, gradX ea v c * dx c := by
  have cross (b : Fin m → Fin n → ℝ) (z : Fin n → ℝ) :
      (∑ r, ∑ c, gradA z v r c * b r c) = ∑ c, gradX b v c * z c := by
    simp only [gradA,gradX,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [cross ea dx,cross da ex,add_comm]

end AxiomADResearch.NativeExactMatvecHvpCalculus
