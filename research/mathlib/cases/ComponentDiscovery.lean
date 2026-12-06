import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AxiomADResearch.Components

variable {V : Type} [DecidableEq V]

/-- Merge the entire class of b into the class of a. Labels start as id.
This reference implementation uses functional relabeling, not union-find. -/
def merge (labels : V → V) (a b : V) : V → V :=
  fun v => if labels v = labels b then labels a else labels v

def discover (edges : List (V × V)) (labels : V → V) : V → V :=
  edges.foldl (fun l e => merge l e.1 e.2) labels

theorem merge_preserves (l : V → V) (a b u v : V) (h : l u = l v) :
    merge l a b u = merge l a b v := by simp [merge, h]

theorem merge_edge (l : V → V) (a b : V) : merge l a b a = merge l a b b := by
  by_cases h : l a = l b <;> simp [merge, h]

theorem discover_preserves (edges : List (V × V)) (l : V → V) (u v : V) (h : l u = l v) :
    discover edges l u = discover edges l v := by
  induction edges generalizing l with
  | nil => exact h
  | cons e rest ih => exact ih _ (merge_preserves l e.1 e.2 u v h)

theorem discover_edges (edges : List (V × V)) (l : V → V) (e : V × V) (h : e ∈ edges) :
    discover edges l e.1 = discover edges l e.2 := by
  induction edges generalizing l with
  | nil => simp at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · exact discover_preserves rest _ _ _ (merge_edge l e.1 e.2)
    · exact ih _ hr

/-- The labels always refine any partition that respects all processed edges.
This proves discovery finds the finest admissible partition, not just one
arbitrary block certificate. -/
theorem merge_refines {W : Type} (l : V → V) (p : V → W) (a b : V)
    (hl : ∀ u v, l u = l v → p u = p v) (he : p a = p b) :
    ∀ u v, merge l a b u = merge l a b v → p u = p v := by
  intro u v h
  unfold merge at h
  by_cases hu : l u = l b <;> by_cases hv : l v = l b <;> simp only [hu, hv, ite_true, ite_false] at h
  · exact (hl u b hu).trans (hl v b hv).symm
  · exact (hl u b hu).trans (he.symm.trans (hl a v h))
  · exact (hl u a h).trans (he.trans (hl v b hv).symm)
  · exact hl u v h

theorem discover_refines {W : Type} (edges : List (V × V)) (l : V → V) (p : V → W)
    (hl : ∀ u v, l u = l v → p u = p v) (he : ∀ e ∈ edges, p e.1 = p e.2) :
    ∀ u v, discover edges l u = discover edges l v → p u = p v := by
  induction edges generalizing l with
  | nil => exact hl
  | cons e rest ih =>
    apply ih (merge l e.1 e.2)
    · exact merge_refines l p e.1 e.2 hl (he e (by simp))
    · intro a ha; exact he a (List.mem_cons_of_mem _ ha)

variable {K : Type} [Field K] [DecidableEq K] {m n : Nat}

/-- The nonzero support graph is bipartite, so rectangular blocks and isolated
rows/columns are handled without assigning numerical zero thresholds. -/
def edges (A : Matrix (Fin m) (Fin n) K) : List ((Fin m ⊕ Fin n) × (Fin m ⊕ Fin n)) :=
  (List.finRange m).flatMap fun i => ((List.finRange n).filter fun j => decide (A i j ≠ 0)).map
    fun j => (Sum.inl i, Sum.inr j)

def labels (A : Matrix (Fin m) (Fin n) K) : Fin m ⊕ Fin n → Fin m ⊕ Fin n := discover (edges A) id

theorem support (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) (h : A i j ≠ 0) :
    labels A (.inl i) = labels A (.inr j) := by
  apply discover_edges (edges A) id (.inl i,.inr j)
  simp [edges, h]

theorem finest (A : Matrix (Fin m) (Fin n) K) {W : Type} (p : Fin m ⊕ Fin n → W)
    (hp : ∀ i j, A i j ≠ 0 → p (.inl i) = p (.inr j)) :
    ∀ u v, labels A u = labels A v → p u = p v := by
  apply discover_refines (edges A) id p
  · intro u v h; exact congrArg p h
  · intro e he
    simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨i,j,hj,rfl⟩ := he
    exact hp i j hj

theorem action (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) (i : Fin m) :
    (∑ j ∈ Finset.univ.filter (fun j => labels A (.inl i) = labels A (.inr j)), A i j * x j) = A.mulVec x i := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hn : labels A (.inl i) ≠ labels A (.inr j) := by simpa using hj
  have hz : A i j = 0 := by by_contra h; exact hn (support A i j h)
  rw [hz, zero_mul]

#eval do
  let a : Matrix (Fin 4) (Fin 3) ℚ := fun i j => if i.val % 2 == j.val % 2 then 1 else 0
  let l := labels a
  unless l (.inl 0) == l (.inl 2) && l (.inl 0) == l (.inr 2) && l (.inl 1) != l (.inl 0) do
    throw (IO.userError "component discovery")
  let b : Matrix (Fin 2) (Fin 2) ℚ := fun i j => if i.val == 0 || j.val == 0 then 1 else 0
  unless labels b (.inl 1) == labels b (.inr 1) do throw (IO.userError "transitive discovery")
  let z : Matrix (Fin 1) (Fin 1) ℚ := 0
  unless labels z (.inl 0) != labels z (.inr 0) do throw (IO.userError "isolated nodes")
  IO.println "PASS automatic support component fixtures"

end AxiomADResearch.Components
