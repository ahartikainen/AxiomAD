import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Std.Data.String.ToInt

namespace AxiomADResearch.IndexedOperators
open scoped BigOperators
variable {K : Type} [Field K]

/-- Checked wire indices; this mirrors the bounded natural field decoder before
machine indexing. Shape bounds are enforced before producing a Fin address. -/
def index (n : Nat) (s : String) : Option (Fin n) := do
  let i ← s.toNat?
  if h : i < n ∧ i ≤ 1000000 then some ⟨i,h.1⟩ else none

theorem index_roundtrip {n : Nat} (i : Fin n) (h : i.val ≤ 1000000) :
    index n i.val.repr = some i := by
  simp [index,Nat.toNat?_repr,i.isLt,h]

theorem index_outside (n i : Nat) (h : n ≤ i) : index n i.repr = none := by
  simp [index,Nat.toNat?_repr,not_lt.mpr h]

def decodeIndices (n : Nat) (xs : List String) : Option (List (Fin n)) :=
  xs.mapM (index n)

theorem indices_roundtrip {n : Nat} (xs : List (Fin n))
    (h : ∀ i ∈ xs, i.val ≤ 1000000) :
    decodeIndices n (xs.map (fun i => i.val.repr)) = some xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [decodeIndices,List.mapM_map] at ht
    simp [decodeIndices,List.mapM_cons,List.mapM_map,index_roundtrip i (h i (by simp)),ht]

/-- Indexing does not duplicate work for the primal; the pullback must add
all occurrences. This includes repeated addresses and empty vectors. -/
def gather {m n : Nat} (g : Fin m → Fin n) (x : Fin n → K) : Fin m → K := fun i => x (g i)
def scatter {m n : Nat} (g : Fin m → Fin n) (w : Fin m → K) : Fin n → K :=
  fun j => ∑ i, if g i = j then w i else 0

def scatterLoop {n : Nat} (entries : List (Fin n × K)) (init : Fin n → K) : Fin n → K :=
  entries.foldl (fun acc e j => acc j + if e.1 = j then e.2 else 0) init

theorem scatterLoop_sum {n : Nat} (entries : List (Fin n × K)) (init : Fin n → K) (j : Fin n) :
    scatterLoop entries init j = init j + (entries.map (fun e => if e.1 = j then e.2 else 0)).sum := by
  induction entries generalizing init with
  | nil => simp [scatterLoop]
  | cons e es ih =>
    simp only [scatterLoop,List.foldl_cons,List.map_cons,List.sum_cons]
    rw [show es.foldl (fun acc e j => acc j + if e.1 = j then e.2 else 0)
        (fun j => init j + if e.1 = j then e.2 else 0) j =
        (init j + if e.1 = j then e.2 else 0) + (es.map (fun e => if e.1 = j then e.2 else 0)).sum from
        ih _]
    ring

theorem scatterLoop_correct {m n : Nat} (g : Fin m → Fin n) (w : Fin m → K) :
    scatterLoop ((List.finRange m).map fun i => (g i,w i)) (fun _ => 0) = scatter g w := by
  funext j
  simp only [scatterLoop_sum,zero_add,List.map_map,Function.comp_def,scatter]
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem gather_pair {m n : Nat} (g : Fin m → Fin n) (x : Fin n → K) (w : Fin m → K) :
    (∑ i, w i * gather g x i) = ∑ j, scatter g w j * x j := by
  symm
  simp only [gather,scatter,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (g i)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

omit [Field K] in
theorem gather_composition {m n p : Nat} (g : Fin m → Fin n) (h : Fin p → Fin m) (x : Fin n → K) :
    gather h (gather g x) = gather (g ∘ h) x := rfl

theorem broadcast_pair {m : Nat} (x : K) (w : Fin m → K) :
    (∑ i, w i * x) = (∑ i, w i)*x := by rw [Finset.sum_mul]

end AxiomADResearch.IndexedOperators
