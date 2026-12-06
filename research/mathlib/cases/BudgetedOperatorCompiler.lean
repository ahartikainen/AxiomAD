import FixedOperatorCompiler
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.BudgetedCompiler

open AxiomADResearch
variable {m n : Nat}

/-- Exact rational residual certificates are computed at compile time. They
are uniform on componentwise bounded inputs and adjoint seeds. -/
def rowBound (A P : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) : ℚ := ∑ j, |A i j-P i j|

def maxList (xs : List ℚ) : ℚ := xs.foldr max 0

private theorem maxList_nonneg (xs : List ℚ) : 0 ≤ maxList xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right _ _)

private theorem le_maxList (x : ℚ) (xs : List ℚ) (h : x ∈ xs) : x ≤ maxList xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

def residualRadius (A P : Matrix (Fin m) (Fin n) ℚ) : ℚ :=
  max (maxList ((List.finRange m).map (rowBound A P)))
      (maxList ((List.finRange n).map (rowBound A.transpose P.transpose)))

private theorem row_le_radius (A P : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    rowBound A P i ≤ residualRadius A P :=
  (le_maxList _ _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)).trans (le_max_left _ _)

private theorem col_le_radius (A P : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    rowBound A.transpose P.transpose j ≤ residualRadius A P :=
  (le_maxList _ _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)).trans (le_max_right _ _)

theorem residual_nonneg (A P : Matrix (Fin m) (Fin n) ℚ) : 0 ≤ residualRadius A P :=
  (maxList_nonneg _).trans (le_max_left _ _)

theorem action_error (A P : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℚ) (s : ℚ)
    (hx : ∀ j, |x j| ≤ s) (i : Fin m) :
    |A.mulVec x i - P.mulVec x i| ≤ rowBound A P i * max 0 s := by
  have he : A.mulVec x i - P.mulVec x i = ∑ j : Fin n, (A i j-P i j)*x j := by
    simp only [Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ j : Fin n, |(A i j-P i j)*x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, |A i j-P i j| * max 0 s := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hx j).trans (le_max_right _ _)) (abs_nonneg _)
    _ = _ := by rw [rowBound,Finset.sum_mul]

/-- Store only the proposed executable kernel and a computed error bound.
The original and approximate dense matrices occur in erased proof fields,
not as retained runtime arrays. -/
structure Certified (A : Matrix (Fin m) (Fin n) ℚ) (s : ℚ) where
  kernel : FixedCompiler.Kernel ℚ m n
  error : ℚ
  nonnegative : 0 ≤ error
  forward : ∀ (x : Vector ℚ n), (∀ j, |x.get j| ≤ s) → ∀ i,
    |A.mulVec x.get i - (FixedCompiler.run kernel x).get i| ≤ error
  reverse : ∀ (w : Vector ℚ m), (∀ i, |w.get i| ≤ s) → ∀ j,
    |A.transpose.mulVec w.get j - (FixedCompiler.reverse kernel w).get j| ≤ error

def exactCandidate (A : Matrix (Fin m) (Fin n) ℚ) (s : ℚ) (p : FixedCompiler.Certified A) : Certified A s :=
  ⟨p.kernel,0,le_rfl,fun x _ i => by rw [p.primal]; simp,
    fun w _ j => by rw [p.adjoint]; simp⟩

def approximate (A P : Matrix (Fin m) (Fin n) ℚ) (s : ℚ) (p : FixedCompiler.Certified P) : Certified A s :=
  ⟨p.kernel,residualRadius A P * max 0 s,
    mul_nonneg (residual_nonneg A P) (le_max_left _ _),
    fun x hx i => by
      rw [p.primal]
      exact (action_error A P x.get s hx i).trans (mul_le_mul_of_nonneg_right (row_le_radius A P i) (le_max_left _ _)),
    fun w hw j => by
      rw [p.adjoint]
      exact (action_error A.transpose P.transpose w.get s hw j).trans (mul_le_mul_of_nonneg_right (col_le_radius A P j) (le_max_left _ _))⟩

/-- Greedy truncated low-rank candidate. It is not asserted to be the best
rank-k approximation. The original matrix is compared to the actual emitted
factor plan, and residual bounds include both orientations. -/
def truncated (A : Matrix (Fin m) (Fin n) ℚ) (s : ℚ) (k : Nat) : Certified A s :=
  let fs := (LowRank.decompose k A).1
  let P := LowRank.reconstruct fs
  approximate A P s (FixedCompiler.ofTyped P (FixedCompiler.factorPlan fs) (FixedCompiler.factor_plan_sound fs))

def candidates (A : Matrix (Fin m) (Fin n) ℚ) (s : ℚ) (rankBudget : Nat) : List (Certified A s) :=
  (FixedCompiler.candidates rankBudget A).map (exactCandidate A s) ++
    (List.range (rankBudget+1)).map (truncated A s)

/-- Work and storage are the previous compiler's model. Error is an exact
rational absolute bound. A nonnegative rounding reserve is a separate,
externally certified allowance, not a proof of IEEE arithmetic. -/
structure Budget where
  maxWork : Nat
  maxStorage : Nat
  tolerance : ℚ
  roundingReserve : ℚ
  workWeight : Nat
  storageWeight : Nat
  errorWeight : Nat
  deriving Repr

def feasible (b : Budget) (p : Certified (m := m) (n := n) A s) : Bool :=
  let c := FixedCompiler.costs p.kernel
  decide (c.work ≤ b.maxWork ∧ c.storage ≤ b.maxStorage ∧ 0 ≤ b.roundingReserve ∧
    p.error+b.roundingReserve ≤ b.tolerance)

def score (b : Budget) (p : Certified (m := m) (n := n) A s) : ℚ :=
  let c := FixedCompiler.costs p.kernel
  (b.workWeight : ℚ)*c.work + (b.storageWeight : ℚ)*c.storage + (b.errorWeight : ℚ)*p.error

/-- Compare exact rational scores, reject infeasible plans before comparison,
and break ties by enumeration order. -/
def choose (b : Budget) : List (Certified (m := m) (n := n) A s) → Option (Certified A s)
  | [] => none
  | p::rest =>
    let r := choose b rest
    if feasible b p then
      match r with
      | none => some p
      | some q => if score b p ≤ score b q then some p else some q
    else r

theorem choose_valid (b : Budget) (cs : List (Certified (m := m) (n := n) A s)) (p : Certified A s)
    (h : choose b cs = some p) : p ∈ cs ∧ feasible b p = true := by
  induction cs with
  | nil => simp [choose] at h
  | cons a rest ih =>
    simp only [choose] at h
    split at h
    next ha =>
      split at h
      · cases h; exact ⟨by simp,ha⟩
      · rename_i r hr
        split at h
        · cases h; exact ⟨by simp,ha⟩
        · cases h; have hp := ih hr; exact ⟨List.mem_cons_of_mem _ hp.1,hp.2⟩
    next =>
      have hp := ih h
      exact ⟨List.mem_cons_of_mem _ hp.1,hp.2⟩

theorem choose_none (b : Budget) (cs : List (Certified (m := m) (n := n) A s)) :
    choose b cs = none ↔ ∀ p ∈ cs, feasible b p = false := by
  induction cs with
  | nil => simp [choose]
  | cons a rest ih =>
    simp only [choose]
    split
    next ha =>
      constructor
      · intro h; split at h
        · contradiction
        · split at h <;> contradiction
      · intro h; have hf := h a (by simp); simp [ha] at hf
    next ha =>
      rw [ih]
      constructor
      · intro h p hp
        rcases List.mem_cons.mp hp with rfl | hr
        · simpa using ha
        · exact h p hr
      · intro h p hp; exact h p (List.mem_cons_of_mem _ hp)

theorem choose_optimal (b : Budget) (cs : List (Certified (m := m) (n := n) A s)) (p : Certified A s)
    (h : choose b cs = some p) (q : Certified A s) (hq : q ∈ cs) (hf : feasible b q = true) :
    score b p ≤ score b q := by
  induction cs generalizing p with
  | nil => simp at hq
  | cons a rest ih =>
    simp only [choose] at h
    rcases List.mem_cons.mp hq with rfl | hr
    · rw [hf] at h
      simp only [ite_true] at h
      split at h
      · cases h; exact le_rfl
      · split at h
        · cases h; exact le_rfl
        · rename_i r he hn; cases h; exact le_of_not_ge hn
    · split at h
      next ha =>
        split at h
        next hn =>
          exact False.elim (by have hc := (choose_none b rest).mp hn q hr; simp [hf] at hc)
        next r he =>
          have hmin := ih r he hr
          split at h
          · rename_i hle; cases h; exact hle.trans hmin
          · cases h; exact hmin
      next => exact ih p h hr

/-- The selected plan satisfies every supplied budget. In particular no
lower-cost approximation is accepted just because its error is small on a
sample of parameter or input values. -/
theorem selected_bounds (b : Budget) (cs : List (Certified (m := m) (n := n) A s)) (p : Certified A s)
    (h : choose b cs = some p) :
    (FixedCompiler.costs p.kernel).work ≤ b.maxWork ∧
    (FixedCompiler.costs p.kernel).storage ≤ b.maxStorage ∧
    0 ≤ b.roundingReserve ∧ p.error+b.roundingReserve ≤ b.tolerance := by
  exact of_decide_eq_true (choose_valid b cs p h).2

theorem selected_forward (b : Budget) (cs : List (Certified (m := m) (n := n) A s)) (p : Certified A s)
    (h : choose b cs = some p) (x : Vector ℚ n) (hx : ∀ j, |x.get j| ≤ s) (i : Fin m)
    (y : ℚ) (hr : |(FixedCompiler.run p.kernel x).get i-y| ≤ b.roundingReserve) :
    |A.mulVec x.get i-y| ≤ b.tolerance := by
  exact ((abs_sub_le _ _ _).trans (add_le_add (p.forward x hx i) hr)).trans (selected_bounds b cs p h).2.2.2

theorem selected_reverse (b : Budget) (cs : List (Certified (m := m) (n := n) A s)) (p : Certified A s)
    (h : choose b cs = some p) (w : Vector ℚ m) (hw : ∀ i, |w.get i| ≤ s) (j : Fin n)
    (y : ℚ) (hr : |(FixedCompiler.reverse p.kernel w).get j-y| ≤ b.roundingReserve) :
    |A.transpose.mulVec w.get j-y| ≤ b.tolerance := by
  exact ((abs_sub_le _ _ _).trans (add_le_add (p.reverse w hw j) hr)).trans (selected_bounds b cs p h).2.2.2

#eval do
  let a : Matrix (Fin 4) (Fin 4) ℚ := fun i j => 1 + if i = j then (1/100 : ℚ) else 0
  let cs := candidates a 2 1
  let tight : Budget := ⟨1000,1000,0,0,1,1,1⟩
  let some e := choose tight cs | throw (IO.userError "exact fallback")
  unless e.error == 0 do throw (IO.userError "approximation at zero tolerance")
  let loose : Budget := ⟨1000,8,1/10,0,1,1,1⟩
  let some p := choose loose cs | throw (IO.userError "feasible approximation missed")
  unless p.error > 0 && p.error ≤ loose.tolerance do throw (IO.userError "residual certificate")
  let x : Vector ℚ 4 := Vector.ofFn fun _ => 2
  unless (List.finRange 4).all (fun i => |a.mulVec x.get i - (FixedCompiler.run p.kernel x).get i| ≤ p.error) do
    throw (IO.userError "approximate action certificate")
  let impossible : Budget := ⟨0,0,0,0,1,1,1⟩
  unless (choose impossible cs).isNone do throw (IO.userError "infeasible plan accepted")
  IO.println "PASS exact/approximate multi-budget operator selection fixtures"

end AxiomADResearch.BudgetedCompiler
