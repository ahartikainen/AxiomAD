import IndexedOperators
import ReductionTreeError
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace AxiomADResearch.NativeVectorPullback
open scoped BigOperators
open IndexedOperators (gather scatter gather_pair)
variable {K : Type} [Field K]

/-- Scalarize the actual row traversal into entry occurrences. Repeated
    source indices and reused coefficient tape indices are intentionally
    retained. For a fixed coefficient the corresponding tangent is zero;
    inactive-coefficient pruning uses the parameter-activity contract. -/
def forward (row : Fin e → Fin m) (col : Fin e → Fin n) (coef : Fin e → Fin q)
    (x : Fin n → K) (c : Fin q → K) : Fin m → K :=
  scatter row (fun i => c (coef i)*x (col i))

def jvp (row : Fin e → Fin m) (col : Fin e → Fin n) (coef : Fin e → Fin q)
    (x dx : Fin n → K) (c dc : Fin q → K) : Fin m → K :=
  scatter row (fun i => dc (coef i)*x (col i)+c (coef i)*dx (col i))

def inputPull (row : Fin e → Fin m) (col : Fin e → Fin n) (coef : Fin e → Fin q)
    (c : Fin q → K) (w : Fin m → K) : Fin n → K :=
  scatter col (fun i => w (row i)*c (coef i))

def coeffPull (row : Fin e → Fin m) (col : Fin e → Fin n) (coef : Fin e → Fin q)
    (x : Fin n → K) (w : Fin m → K) : Fin q → K :=
  scatter coef (fun i => w (row i)*x (col i))

/-- The two reverse accumulation loops implement the transpose of the
    local JVP, including contributions to both active factors. This covers
    dense, sparse, batched and other row formats when their enumeration
    produces the corresponding entry occurrences. -/
theorem mixed_pair (row : Fin e → Fin m) (col : Fin e → Fin n) (coef : Fin e → Fin q)
    (x dx : Fin n → K) (c dc : Fin q → K) (w : Fin m → K) :
    (∑ j, jvp row col coef x dx c dc j * w j) =
      (∑ j, inputPull row col coef c w j * dx j) +
      (∑ j, coeffPull row col coef x w j * dc j) := by
  simp only [jvp,inputPull,coeffPull,← gather_pair]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold gather
  ring

/-- Exact derivative along arbitrary differentiable scalar curves, not
    merely a formal algebraic pairing with an unspecified JVP. -/
theorem forward_jvp (row : Fin e → Fin m) (col : Fin e → Fin n) (coef : Fin e → Fin q)
    (x : Fin n → ℝ → ℝ) (c : Fin q → ℝ → ℝ) (dx : Fin n → ℝ) (dc : Fin q → ℝ)
    (t : ℝ) (hx : ∀ j, HasDerivAt (x j) (dx j) t) (hc : ∀ j, HasDerivAt (c j) (dc j) t)
    (j : Fin m) : HasDerivAt (fun z => forward row col coef (fun k => x k z) (fun k => c k z) j)
      (jvp row col coef (fun k => x k t) dx (fun k => c k t) dc j) t := by
  unfold forward jvp scatter
  apply HasDerivAt.fun_sum
  intro i _
  by_cases h : row i = j
  · simp only [h,ite_true]
    exact (hc (coef i)).mul (hx (col i))
  · simp only [h,ite_false]
    exact hasDerivAt_const t 0

/-- The flat batched address in first_order.rs, both source and destination
    use this formula with their own matrix dimension. -/
def address (width inner : Nat) (b i k : Nat) : Nat := (b*width+i)*inner+k

theorem address_bound (outer width inner : Nat) (b : Fin outer) (i : Fin width) (k : Fin inner) :
    address width inner b.val i.val k.val < outer*width*inner := by
  unfold address
  have h : b.val*width+i.val < outer*width := by
    calc
      _ < b.val*width+width := Nat.add_lt_add_left i.isLt _
      _ = (b.val+1)*width := by ring
      _ ≤ outer*width := Nat.mul_le_mul_right _ b.isLt
  calc
    _ < (b.val*width+i.val)*inner+inner := Nat.add_lt_add_left k.isLt _
    _ = (b.val*width+i.val+1)*inner := by ring
    _ ≤ outer*width*inner := Nat.mul_le_mul_right _ h

/-- The merge is over private per-shard gradient buffers. The equality
    includes overlapping destinations across shards, not only disjoint rows.
    Physical race freedom still requires the runtime to allocate disjoint
    buffers and use an ordered join. -/
def shardScatter (owner : Fin e → Fin k) (ix : Fin e → Fin n) (v : Fin e → K)
    (shard : Fin k) (j : Fin n) : K :=
  ∑ i ∈ Finset.univ.filter (fun i => owner i = shard), if ix i = j then v i else 0

theorem shard_merge (owner : Fin e → Fin k) (ix : Fin e → Fin n) (v : Fin e → K) (j : Fin n) :
    (∑ s, shardScatter owner ix v s j) = scatter ix v j := by
  exact ReductionTreeError.shard_partition owner (fun i => if ix i = j then v i else 0)

theorem shard_coeff_pull (owner : Fin e → Fin k) (row : Fin e → Fin m) (col : Fin e → Fin n)
    (coef : Fin e → Fin q) (x : Fin n → K) (w : Fin m → K) :
    (fun j => ∑ s, shardScatter owner coef (fun i => w (row i)*x (col i)) s j) =
      coeffPull row col coef x w := by
  funext j
  exact shard_merge _ _ _ _

end AxiomADResearch.NativeVectorPullback
