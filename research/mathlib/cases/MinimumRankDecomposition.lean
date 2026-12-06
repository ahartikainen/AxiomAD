import LowRankDecomposition
import Mathlib.LinearAlgebra.Matrix.Rank

namespace AxiomADResearch.MinimumRank

open AxiomADResearch.LowRank
open Module Submodule

variable {K : Type} [Field K] [DecidableEq K] {m n : Nat}

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

noncomputable def colSpace (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin m → K) :=
  Submodule.span K (Set.range A.col)

omit [DecidableEq K] in
private theorem col_mem (A : Matrix (Fin m) (Fin n) K) (j : Fin n) : A.col j ∈ colSpace A :=
  Submodule.subset_span (Set.mem_range_self j)

omit [DecidableEq K] in
private theorem residual_col (A : Matrix (Fin m) (Fin n) K) (r : Fin m) (c j : Fin n) :
    (A - outer (pivotFactor A r c)).col j = A.col j - (A r j / A r c) • A.col c := by
  funext i
  simp [outer, pivotFactor, get_ofFn', Matrix.col_apply, mul_comm]

omit [DecidableEq K] in
/-- The nonzero pivot column is complementary to the residual column space:
all residual columns vanish at the pivot row. Thus rank drops by exactly one. -/
theorem peel_rank (A : Matrix (Fin m) (Fin n) K) (r : Fin m) (c : Fin n) (hp : A r c ≠ 0) :
    (A - outer (pivotFactor A r c)).rank + 1 = A.rank := by
  classical
  let R := A - outer (pivotFactor A r c)
  let U := colSpace R
  let V := K ∙ A.col c
  have hu : U ≤ colSpace A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [show R.col j = A.col j - (A r j / A r c) • A.col c from residual_col A r c j]
    exact Submodule.sub_mem _ (col_mem A j) (Submodule.smul_mem _ _ (col_mem A c))
  have hv : V ≤ colSpace A := by
    apply Submodule.span_le.mpr
    intro x hx
    have he : x = A.col c := Set.mem_singleton_iff.mp hx
    rw [he]
    exact col_mem A c
  have he : U ⊔ V = colSpace A := by
    apply le_antisymm (sup_le hu hv)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨R.col j, col_mem R j, (A r j / A r c) • A.col c, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [show R.col j = A.col j - (A r j / A r c) • A.col c from residual_col A r c j, sub_add_cancel]
  have hz : ∀ x ∈ U, x r = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun v _ => v r = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j,rfl⟩; exact peel_row A r c j hp
    · rfl
    · intro a b _ _ ha hb; change a r + b r = 0; rw [ha,hb,add_zero]
    · intro a x _ hx; change a * x r = 0; rw [hx,mul_zero]
  have hd : Disjoint U V := by
    apply Submodule.disjoint_def.mpr
    intro x hx hvx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hvx
    have hh : a * A r c = 0 := by rw [← hz x hx, ← ha]; rfl
    have ha0 : a = 0 := (mul_eq_zero.mp hh).resolve_right hp
    rw [← ha,ha0,zero_smul]
  have hn : A.col c ≠ 0 := by
    intro h; exact hp (congrFun h r)
  have hdims := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [he, hd.eq_bot, finrank_bot, add_zero, show Module.finrank K V = 1 from finrank_span_singleton hn] at hdims
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  exact hdims.symm

omit [DecidableEq K] in
theorem zero_of_rank_zero (A : Matrix (Fin m) (Fin n) K) (h : A.rank = 0) : A = 0 := by
  have hs : colSpace A = ⊥ := Submodule.finrank_eq_zero.mp (A.rank_eq_finrank_span_cols ▸ h)
  ext i j
  have hm := col_mem A j
  rw [hs] at hm
  have hz : A.col j = 0 := by simpa using hm
  exact congrFun hz i

/-- For any exact rank budget, the existing greedy algorithm returns exactly
rank(A) factors and zero residual. The proof applies to its actual pivot policy. -/
theorem optimal_decomposition (fuel : Nat) (A : Matrix (Fin m) (Fin n) K) (h : A.rank ≤ fuel) :
    (decompose fuel A).1.length = A.rank ∧ (decompose fuel A).2 = 0 := by
  induction fuel generalizing A with
  | zero =>
    have hz := Nat.eq_zero_of_le_zero h
    simp [decompose, zero_of_rank_zero A hz]
  | succ k ih =>
    simp only [decompose]
    split
    · rename_i hn
      have hz := no_pivot_zero A hn
      simp [hz, Matrix.rank_zero]
    · rename_i r c hp
      have hd := peel_rank A r c (pivot_nonzero A r c hp)
      have hr := ih (A - outer (pivotFactor A r c)) (by omega)
      simp only [List.length_cons, hr.1, hr.2, hd, and_self]

omit [DecidableEq K] in
private theorem rank_reconstruct_le (fs : List (Factor K m n)) : (reconstruct fs).rank ≤ fs.length := by
  classical
  induction fs with
  | nil => simp [reconstruct, Matrix.rank_zero]
  | cons f rest ih =>
    let U := colSpace (reconstruct rest)
    let V := K ∙ f.u.get
    have hs : colSpace (reconstruct (f::rest)) ≤ U ⊔ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply Submodule.mem_sup.mpr
      refine ⟨(reconstruct rest).col j, col_mem _ j, f.v.get j • f.u.get, ?_, ?_⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · funext i
        simp [reconstruct, outer, Matrix.col_apply]
        ring
    have hV : Module.finrank K V ≤ 1 := by
      by_cases h : f.u.get = 0
      · change Module.finrank K (K ∙ f.u.get) ≤ 1
        rw [h]
        rw [show (K ∙ (0 : Fin m → K)) = ⊥ by simp, finrank_bot]
        omega
      · rw [show Module.finrank K V = 1 from finrank_span_singleton h]
    have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
    have hf := Submodule.finrank_mono hs
    change Module.finrank K (colSpace (reconstruct (f::rest))) ≤ _ at hf
    unfold colSpace at hf
    rw [← Matrix.rank_eq_finrank_span_cols] at hf
    rw [Matrix.rank_eq_finrank_span_cols] at ih
    change Module.finrank K U ≤ rest.length at ih
    simp only [List.length_cons]
    omega

/-- No exact sum of rank-one terms can have fewer terms than our full
algorithm's output. This is minimum algebraic rank, not numerical rank. -/
theorem minimal_factor_count (A : Matrix (Fin m) (Fin n) K) (fs : List (Factor K m n))
    (h : reconstruct fs = A) : (decompose m A).1.length ≤ fs.length := by
  rw [(optimal_decomposition m A (Matrix.rank_le_height A)).1, ← h]
  exact rank_reconstruct_le fs

#eval do
  let a : Matrix (Fin 3) (Fin 4) ℚ := fun i j => (i.val+1 : ℚ)*(j.val+2)
  unless (decompose 3 a).1.length == 1 do throw (IO.userError "rank one minimal")
  let b : Matrix (Fin 3) (Fin 3) ℚ := fun i j => if i = j then 1 else 0
  unless (decompose 3 b).1.length == 3 do throw (IO.userError "full rank minimal")
  IO.println "PASS exact minimum-rank factor fixtures"

end AxiomADResearch.MinimumRank
