import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

namespace AxiomADResearch.LowRank

variable {K : Type} [Field K] [DecidableEq K] {m n : Nat}

structure Factor (K : Type) (m n : Nat) where
  u : Vector K m
  v : Vector K n

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def outer (f : Factor K m n) : Matrix (Fin m) (Fin n) K := fun i j => f.u.get i * f.v.get j

def pivotFactor (A : Matrix (Fin m) (Fin n) K) (r : Fin m) (c : Fin n) : Factor K m n :=
  ⟨Vector.ofFn (fun i => A i c), Vector.ofFn (fun j => A r j / A r c)⟩

omit [DecidableEq K] in
/-- The pivot eliminates its row and column in exact arithmetic. -/
theorem peel_row (A : Matrix (Fin m) (Fin n) K) (r : Fin m) (c : Fin n) (j : Fin n)
    (h : A r c ≠ 0) : (A - outer (pivotFactor A r c)) r j = 0 := by
  simp only [Matrix.sub_apply, outer, pivotFactor, get_ofFn']
  field_simp [h]
  ring

omit [DecidableEq K] in
theorem peel_column (A : Matrix (Fin m) (Fin n) K) (r : Fin m) (c : Fin n) (i : Fin m)
    (h : A r c ≠ 0) : (A - outer (pivotFactor A r c)) i c = 0 := by
  simp [outer, pivotFactor, get_ofFn', h]

def findPivot (A : Matrix (Fin m) (Fin n) K) : Option (Fin m × Fin n) :=
  ((List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))).find?
    (fun p => decide (A p.1 p.2 ≠ 0))

theorem no_pivot_zero (A : Matrix (Fin m) (Fin n) K) (h : findPivot A = none) : A = 0 := by
  have hn := List.find?_eq_none.mp h
  ext i j
  have hm : (i,j) ∈ (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (i,j))) := by simp
  simpa using hn (i,j) hm

theorem pivot_nonzero (A : Matrix (Fin m) (Fin n) K) (r : Fin m) (c : Fin n)
    (h : findPivot A = some (r,c)) : A r c ≠ 0 := by
  unfold findPivot at h
  have hh := List.find?_some h
  exact of_decide_eq_true hh

/-- Fuel-bounded greedy exact decomposition. Residual is a reference matrix
expression, not yet an in-place numerical elimination implementation. -/
def decompose : Nat → Matrix (Fin m) (Fin n) K → List (Factor K m n) × Matrix (Fin m) (Fin n) K
  | 0, A => ([], A)
  | fuel+1, A =>
    match findPivot A with
    | none => ([], A)
    | some (r,c) =>
      let f := pivotFactor A r c
      let p := decompose fuel (A - outer f)
      (f :: p.1, p.2)

def reconstruct : List (Factor K m n) → Matrix (Fin m) (Fin n) K
  | [] => 0
  | f :: rest => outer f + reconstruct rest

theorem reconstruction (fuel : Nat) (A : Matrix (Fin m) (Fin n) K) :
    reconstruct (decompose fuel A).1 + (decompose fuel A).2 = A := by
  induction fuel generalizing A with
  | zero => simp [decompose, reconstruct]
  | succ k ih =>
    simp only [decompose]
    split
    · simp [reconstruct]
    · rename_i r c hp
      simp only [reconstruct]
      rw [add_assoc, ih]
      abel

theorem factor_bound (fuel : Nat) (A : Matrix (Fin m) (Fin n) K) :
    (decompose fuel A).1.length ≤ fuel := by
  induction fuel generalizing A with
  | zero => simp [decompose]
  | succ k ih =>
    simp only [decompose]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

/-- The nonzero row set strictly shrinks at every nonzero pivot. -/
noncomputable def activeRows (A : Matrix (Fin m) (Fin n) K) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => ∃ j, A i j ≠ 0

theorem peel_progress (A : Matrix (Fin m) (Fin n) K) (r : Fin m) (c : Fin n)
    (hp : A r c ≠ 0) :
    (activeRows (A - outer (pivotFactor A r c))).card < (activeRows A).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hn
    have hz : ∀ j, A i j = 0 := fun j => by
      by_contra hj
      exact hn ⟨j,hj⟩
    obtain ⟨j,hj⟩ := hi
    exact hj (by simp [outer, pivotFactor, get_ofFn', hz])
  · intro he
    have h : r ∈ activeRows A := by simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨c,hp⟩
    rw [← he] at h
    simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨j,hj⟩ := h
    exact hj (peel_row A r c j hp)

/-- Sufficient fuel guarantees an exactly zero residual. The proof does not
claim minimum rank or numerical stability of the first-nonzero-pivot policy. -/
theorem zero_residual_of_row_bound (fuel : Nat) (A : Matrix (Fin m) (Fin n) K)
    (h : (activeRows A).card ≤ fuel) : (decompose fuel A).2 = 0 := by
  classical
  induction fuel generalizing A with
  | zero =>
    have he : activeRows A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    change A = 0
    ext i j
    by_contra hn
    have hm : i ∈ activeRows A := by
      simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, fun hz => hn (by simpa using hz)⟩
    rw [he] at hm
    exact Finset.notMem_empty i hm
  | succ k ih =>
    simp only [decompose]
    split
    · rename_i hp
      exact no_pivot_zero A hp
    · rename_i r c hp
      apply ih
      have hh := peel_progress A r c (pivot_nonzero A r c hp)
      omega

theorem full_decomposition (A : Matrix (Fin m) (Fin n) K) : (decompose m A).2 = 0 := by
  apply zero_residual_of_row_bound
  simpa using (Finset.card_le_univ (activeRows A))

/-- Only discard the residual if an exact zero scan succeeds. -/
def recognize (fuel : Nat) (A : Matrix (Fin m) (Fin n) K) : Option (List (Factor K m n)) :=
  let p := decompose fuel A
  if (findPivot p.2).isNone then some p.1 else none

theorem recognized_exact (fuel : Nat) (A : Matrix (Fin m) (Fin n) K) (fs : List (Factor K m n))
    (h : recognize fuel A = some fs) : reconstruct fs = A ∧ fs.length ≤ fuel := by
  change (if (findPivot (decompose fuel A).2).isNone then some (decompose fuel A).1 else none) = some fs at h
  split at h
  next hc =>
    cases h
    have hz : (decompose fuel A).2 = 0 := no_pivot_zero _ (Option.isNone_iff_eq_none.mp hc)
    constructor
    · simpa only [hz, add_zero] using reconstruction fuel A
    · exact factor_bound fuel A
  next => contradiction

/-- With one unit of fuel per row, recognition always succeeds. In practice
small budgets are used to find economical factors; this is a completeness
bound for exact decomposition, not an optimal-rank theorem. -/
theorem full_recognize (A : Matrix (Fin m) (Fin n) K) : ∃ fs, recognize m A = some fs := by
  have hz := full_decomposition A
  have hn : findPivot (0 : Matrix (Fin m) (Fin n) K) = none := by
    apply List.find?_eq_none.mpr
    intro a _
    simp
  refine ⟨(decompose m A).1, ?_⟩
  simp [recognize, hz, hn]

def applyFactor (f : Factor K m n) (x : Fin n → K) : Fin m → K :=
  let d := dotProduct f.v.get x
  fun i => f.u.get i * d

def applyFactors (fs : List (Factor K m n)) (x : Fin n → K) : Fin m → K :=
  fs.foldr (fun f y => applyFactor f x + y) 0

omit [DecidableEq K] in
private theorem factor_action (f : Factor K m n) (x : Fin n → K) :
    (outer f).mulVec x = applyFactor f x := by
  funext i
  simp only [Matrix.mulVec, outer, applyFactor, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq K] in
theorem action (fs : List (Factor K m n)) (x : Fin n → K) :
    (reconstruct fs).mulVec x = applyFactors fs x := by
  induction fs with
  | nil => simp [reconstruct, applyFactors]
  | cons f fs ih =>
    simp only [reconstruct, Matrix.add_mulVec, factor_action, ih, applyFactors, List.foldr_cons]

#eval do
  let a : Matrix (Fin 3) (Fin 3) ℚ := fun i j => if i = j && i.val < 2 then 1 else 0
  unless (recognize 1 a).isNone do throw (IO.userError "rank two accepted as rank one")
  let some fs := recognize 2 a | throw (IO.userError "rank two rejected")
  unless fs.length == 2 do throw (IO.userError "rank two factor count")
  unless applyFactors fs (fun i => i.val + 2) 1 == 3 do throw (IO.userError "rank two action")
  unless (recognize 0 (fun _ _ : Fin 3 => (0 : ℚ))).isSome do throw (IO.userError "zero budget")
  for seed in List.range 20 do
    let b : Matrix (Fin 3) (Fin 4) ℚ := fun i j =>
      ((i.val : ℚ) + 1) * ((j.val : ℚ) - ((seed : Nat) : ℚ)) + ((i.val : ℚ) - ((seed : Nat) : ℚ)) * (j.val + 2)
    let some bs := recognize 3 b | throw (IO.userError "full decomposition failed")
    let x : Fin 4 → ℚ := fun j => (j.val : ℚ) - 2
    unless (List.finRange 3).all (fun i => applyFactors bs x i == b.mulVec x i) do
      throw (IO.userError "generated factor action")
  IO.println "PASS exact rank-two and 20 generated decomposition fixtures"

end AxiomADResearch.LowRank
