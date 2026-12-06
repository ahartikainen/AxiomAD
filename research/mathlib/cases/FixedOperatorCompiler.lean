import TypedOperatorPlan
import DiagonalRecognition
import SparseRowsRecognition
import LowRankDecomposition
import KroneckerShapeDiscovery
import FinitePlanSearch

namespace AxiomADResearch.FixedCompiler

open AxiomADResearch
variable {K : Type} [Field K] [DecidableEq K] {m n : Nat}

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

/-- Extend the previous shape-typed operator interpreter with compressed sparse
rows and factored Kronecker kernels, retaining explicit forward/adjoint shapes. -/
inductive Kernel (K : Type) (m n : Nat) where
  | typed (p : TypedOperator.Plan K m n)
  | sparse (rows : Vector (List (Fin n × K)) m) (cols : Vector (List (Fin m × K)) n)
  | kron (p : KroneckerShapes.Candidate K m n)

def run (p : Kernel K m n) (x : Vector K n) : Vector K m :=
  match p with
  | .typed q => TypedOperator.run q x
  | .sparse r _ => Vector.ofFn (SparseRows.applyPlan r x.get)
  | .kron q => Vector.ofFn (KroneckerShapes.run q x.get)

def reverse (p : Kernel K m n) (w : Vector K m) : Vector K n :=
  match p with
  | .typed q => TypedOperator.run (TypedOperator.adjoint q) w
  | .sparse _ c => Vector.ofFn (SparseRows.applyPlan c w.get)
  | .kron q => Vector.ofFn (KroneckerShapes.runTranspose q w.get)

/-- Proof-carrying plans can only be constructed with both action contracts.
The proof fields are erased at execution. The matrix denotes FIXED exact data. -/
structure Certified (A : Matrix (Fin m) (Fin n) K) where
  kernel : Kernel K m n
  primal : ∀ x : Vector K n, (run kernel x).get = A.mulVec x.get
  adjoint : ∀ w : Vector K m, (reverse kernel w).get = A.transpose.mulVec w.get

omit [DecidableEq K] in
def ofTyped (A : Matrix (Fin m) (Fin n) K) (p : TypedOperator.Plan K m n)
    (h : TypedOperator.denote p = A) : Certified A :=
  ⟨.typed p, fun x => by rw [run, TypedOperator.run_sound, h], fun w => by
    rw [reverse, TypedOperator.run_sound, TypedOperator.adjoint_sound, h]⟩

omit [DecidableEq K] in
def dense (A : Matrix (Fin m) (Fin n) K) : Certified A :=
  ofTyped A (.dense (Vector.ofFn fun i => Vector.ofFn fun j => A i j)) (by
    ext i j; simp [TypedOperator.denote, get_ofFn'])

def sparse (A : Matrix (Fin m) (Fin n) K) : Certified A :=
  ⟨.sparse (SparseRows.compile A) (SparseRows.compile A.transpose), fun x => by
    funext i; simp only [run, get_ofFn', SparseRows.action], fun w => by
    funext j; simp only [reverse, get_ofFn', SparseRows.action]⟩

omit [DecidableEq K] in
def kron (A : Matrix (Fin m) (Fin n) K) (p : KroneckerShapes.Candidate K m n)
    (h : KroneckerShapes.denote p = A) : Certified A :=
  ⟨.kron p, fun x => by
    funext i; simp only [run, get_ofFn', KroneckerShapes.run_sound, h], fun w => by
    funext j; simp only [reverse, get_ofFn', KroneckerShapes.transpose_sound, h]⟩

omit [DecidableEq K] in
def factorPlan (fs : List (LowRank.Factor K m n)) : TypedOperator.Plan K m n :=
  fs.foldr (fun f p => .add (.outer f.u f.v) p) (.zero m n)

omit [DecidableEq K] in
theorem factor_plan_sound (fs : List (LowRank.Factor K m n)) :
    TypedOperator.denote (factorPlan fs) = LowRank.reconstruct fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change TypedOperator.denote (.add (.outer f.u f.v) (factorPlan fs)) = _
    simp only [TypedOperator.denote, LowRank.reconstruct, ih]
    rfl

def lowrank (budget : Nat) (A : Matrix (Fin m) (Fin n) K) : Option (Certified A) :=
  match h : LowRank.recognize budget A with
  | none => none
  | some fs => some (ofTyped A (factorPlan fs) ((factor_plan_sound fs).trans (LowRank.recognized_exact _ _ _ h).1))

def diagonalSquare (A : Matrix (Fin n) (Fin n) K) : Option (Certified A) :=
  match h : Diagonal.recognize A with
  | none => none
  | some d => some (ofTyped A (.diagonal d) (Diagonal.recognize_sound A d h).symm)

def diagonal (A : Matrix (Fin m) (Fin n) K) : Option (Certified A) :=
  if h : m = n then by subst m; exact diagonalSquare A else none

/-- Exact candidates are generated automatically. Dense fallback is always
available; low-rank search is bounded by the caller's factor budget. -/
def candidates (budget : Nat) (A : Matrix (Fin m) (Fin n) K) : List (Certified A) :=
  [dense A,sparse A] ++ (diagonal A).toList ++ (lowrank budget A).toList ++
    ((KroneckerShapes.discover A).attach.map fun p => kron A p.val (KroneckerShapes.discovery_sound A _ p.property))

omit [DecidableEq K] in
theorem primal_sound (A : Matrix (Fin m) (Fin n) K) (p : Certified A) (x : Vector K n) :
    (run p.kernel x).get = A.mulVec x.get := p.primal x

omit [DecidableEq K] in
theorem adjoint_sound (A : Matrix (Fin m) (Fin n) K) (p : Certified A) (w : Vector K m) :
    (reverse p.kernel w).get = A.transpose.mulVec w.get := p.adjoint w

omit [DecidableEq K] in
theorem duality (A : Matrix (Fin m) (Fin n) K) (p : Certified A) (x : Vector K n) (w : Vector K m) :
    dotProduct (run p.kernel x).get w.get = dotProduct x.get (reverse p.kernel w).get := by
  rw [p.primal, p.adjoint, dotProduct_comm (A.mulVec x.get) w.get]
  exact (Matrix.dotProduct_transpose_mulVec _ _ _).symm

/-- Work counts scalar multiplications for one primal plus one adjoint.
Storage counts retained scalar/index slots, not allocator bytes. No measured
runtime or peak-memory guarantee is claimed by this model. -/
structure Costs where
  work : Nat
  storage : Nat
  deriving Repr

def typedCosts : {a b : Nat} → TypedOperator.Plan K a b → Costs
  | _, _, .zero _ _ => ⟨0,0⟩
  | _, _, .identity _ => ⟨0,0⟩
  | a, b, .dense _ => ⟨2*a*b,a*b⟩
  | a, _, .diagonal _ => ⟨2*a,a⟩
  | a, b, .outer _ _ => ⟨2*(a+b),a+b⟩
  | a, b, .scale _ p => let c := typedCosts p; ⟨c.work+a+b,c.storage+1⟩
  | _, _, .add p q => let a := typedCosts p; let b := typedCosts q; ⟨a.work+b.work,a.storage+b.storage⟩
  | _, _, .chain p q => let a := typedCosts p; let b := typedCosts q; ⟨a.work+b.work,a.storage+b.storage⟩

def countEntries {a b : Nat} (r : Vector (List (Fin b × K)) a) : Nat :=
  (r.toList.map List.length).sum

def costs (p : Kernel K m n) : Costs :=
  match p with
  | .typed q => typedCosts q
  | .sparse r c => ⟨countEntries r + countEntries c,2*(countEntries r+countEntries c)+m+n⟩
  | .kron q =>
    let a := q.rows.a; let b := q.rows.b; let c := q.cols.a; let d := q.cols.b
    ⟨c*b*d+a*b*c+a*d*b+c*d*a,a*c+b*d⟩

def score (workWeight storageWeight : Nat) (p : Certified (K := K) (m := m) (n := n) A) : Nat :=
  workWeight*(costs p.kernel).work + storageWeight*(costs p.kernel).storage

def scored (budget ww sw : Nat) (A : Matrix (Fin m) (Fin n) K) : List (FiniteSearch.Candidate (Certified A)) :=
  (candidates budget A).map fun p => ⟨p, score ww sw p⟩

def select (budget ww sw : Nat) (A : Matrix (Fin m) (Fin n) K) : Option (FiniteSearch.Candidate (Certified A)) :=
  FiniteSearch.best (fun _ => true) (scored budget ww sw A)

theorem select_exists (budget ww sw : Nat) (A : Matrix (Fin m) (Fin n) K) :
    ∃ p, select budget ww sw A = some p := by
  cases h : select budget ww sw A with
  | some p => exact ⟨p,rfl⟩
  | none =>
    have he : FiniteSearch.best (fun _ => true) (scored budget ww sw A) = none := h
    have hm : (⟨dense A,score ww sw (dense A)⟩ : FiniteSearch.Candidate (Certified A)) ∈ scored budget ww sw A := by
      simp [scored,candidates]
    have hf := (FiniteSearch.best_none _ _).mp he _ hm
    simp at hf

theorem select_optimal (budget ww sw : Nat) (A : Matrix (Fin m) (Fin n) K)
    (p : FiniteSearch.Candidate (Certified A)) (h : select budget ww sw A = some p)
    (q : Certified A) (hq : q ∈ candidates budget A) : score ww sw p.plan ≤ score ww sw q := by
  have hb : FiniteSearch.best (fun _ => true) (scored budget ww sw A) = some p := h
  have hp := (FiniteSearch.best_valid _ _ _ hb).1
  obtain ⟨r,_,hr⟩ := List.mem_map.mp hp
  subst p
  exact FiniteSearch.best_min _ _ _ hb ⟨q,score ww sw q⟩ (List.mem_map.mpr ⟨q,hq,rfl⟩) rfl

#eval do
  let a : Matrix (Fin 4) (Fin 4) ℚ := fun i j => if i = j then i.val+1 else 0
  let some e := select 2 1 1 a | throw (IO.userError "diagonal compile")
  unless e.score == 12 do throw (IO.userError "diagonal selected cost")
  let x : Vector ℚ 4 := Vector.ofFn fun _ => 2
  unless (run e.plan.kernel x).get 3 == 8 && (reverse e.plan.kernel x).get 3 == 8 do
    throw (IO.userError "compiled diagonal actions")
  let b : Matrix (Fin 8) (Fin 6) ℚ := fun i j => (i.val+1)*(j.val+2)
  let some f := select 2 1 1 b | throw (IO.userError "low-rank compile")
  let y : Vector ℚ 6 := Vector.ofFn fun j => j.val+1
  unless f.score < 2*8*6+8*6 do throw (IO.userError "no profitable structure selected")
  unless (List.finRange 8).all (fun i => (run f.plan.kernel y).get i == b.mulVec y.get i) do
    throw (IO.userError "compiled low-rank action")
  IO.println "PASS integrated fixed operator compilation fixtures"

end AxiomADResearch.FixedCompiler
