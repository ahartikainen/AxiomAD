import NativeExactMatvecCalculus

/-! Independent fixed-cotangent scalar objective and its coordinate pullback. -/
namespace AxiomADResearch.NativeExactMatvecPullbackCalculus
open scoped BigOperators
set_option autoImplicit false

noncomputable def objective {m n : Nat} (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (v : Fin m → ℝ) : ℝ := ∑ r, v r * NativeExactMatvecCalculus.model a x r

noncomputable def gradX {m n : Nat} (a : Fin m → Fin n → ℝ) (v : Fin m → ℝ) (c : Fin n) : ℝ :=
  ∑ r, a r c * v r

noncomputable def gradA {m n : Nat} (x : Fin n → ℝ) (v : Fin m → ℝ) (r : Fin m) (c : Fin n) : ℝ :=
  x c * v r

theorem objective_transpose {m n : Nat} (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (v : Fin m → ℝ) :
    objective a x v = NativeExactDotCalculus.model (gradX a v) x := by
  unfold objective NativeExactMatvecCalculus.model NativeExactDotCalculus.model gradX
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem objective_partial_x {m n : Nat} (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (v : Fin m → ℝ) (c : Fin n) :
    HasDerivAt (fun t : ℝ => objective a (fun j => x j+t*(if j=c then 1 else 0)) v)
      (gradX a v c) 0 := by
  simpa only [objective_transpose, NativeExactDotCalculus.gradientRight] using
    NativeExactDotCalculus.model_partial_right (gradX a v) x c

theorem objective_partial_a {m n : Nat} (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (v : Fin m → ℝ) (r : Fin m) (c : Fin n) :
    HasDerivAt (fun t : ℝ => objective (fun i j => a i j+t*(if i=r ∧ j=c then 1 else 0)) x v)
      (gradA x v r c) 0 := by
  classical
  have h (i : Fin m) : HasDerivAt (fun t : ℝ =>
      v i * NativeExactMatvecCalculus.model (fun k j => a k j+t*(if k=r ∧ j=c then 1 else 0)) x i)
      (v i * (if i=r then x c else 0)) 0 := by
    have h' := NativeExactMatvecCalculus.model_row_jvp a (fun k j => if k=r ∧ j=c then 1 else 0) x (fun _ => 0) i
    have he : NativeExactMatvecCalculus.tangent a (fun k j => if k=r ∧ j=c then 1 else 0) x (fun _ => 0) i =
        (if i=r then x c else 0) := by
      by_cases hi : i=r
      · subst i; simp [NativeExactMatvecCalculus.tangent,ite_mul]
      · simp [NativeExactMatvecCalculus.tangent,hi]
    rw [he] at h'
    have he' : (fun t : ℝ => NativeExactMatvecCalculus.model
        (fun k j => a k j+t*(if k=r ∧ j=c then 1 else 0)) (fun j => x j+t*0) i) =
        (fun t : ℝ => NativeExactMatvecCalculus.model
        (fun k j => a k j+t*(if k=r ∧ j=c then 1 else 0)) x i) := by
      funext t; simp
    rw [he'] at h'
    exact h'.const_mul (v i)
  simpa [objective,gradA,mul_ite,mul_comm] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)

/-- The pullback also obeys the adjoint identity for arbitrary joint directions. -/
theorem adjoint_identity {m n : Nat} (a da : Fin m → Fin n → ℝ) (x dx : Fin n → ℝ)
    (v : Fin m → ℝ) :
    (∑ r, v r * NativeExactMatvecCalculus.tangent a da x dx r) =
    (∑ r, ∑ c, gradA x v r c * da r c) + ∑ c, gradX a v c * dx c := by
  have hx : objective a dx v = ∑ c, gradX a v c * dx c := objective_transpose a dx v
  have ha : objective da x v = ∑ r, ∑ c, gradA x v r c * da r c := by
    unfold objective NativeExactMatvecCalculus.model gradA
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [← ha, ← hx]
  simp [NativeExactMatvecCalculus.tangent, objective, NativeExactMatvecCalculus.model,
    Finset.sum_add_distrib, mul_add]

end AxiomADResearch.NativeExactMatvecPullbackCalculus
