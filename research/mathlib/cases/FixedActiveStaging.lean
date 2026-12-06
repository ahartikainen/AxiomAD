import FixedOperatorCompiler
import Mathlib.Analysis.Calculus.Deriv.Add

namespace AxiomADResearch.Staging

/-- Source coefficients distinguish observations from differentiated inputs.
Fixed means fixed for this prepared data environment, not fixed forever. -/
inductive Coeff (K : Type) where
  | lit (v : K)
  | data (i : Nat)
  | active (i : Nat)
  | add (a b : Coeff K)
  | mul (a b : Coeff K)
  | neg (a : Coeff K)
  deriving Repr

inductive Residual (K : Type) where
  | lit (v : K)
  | active (i : Nat)
  | add (a b : Residual K)
  | mul (a b : Residual K)
  | neg (a : Residual K)
  deriving Repr

variable {K : Type} [Field K]

def eval (d x : Nat → K) : Coeff K → K
  | .lit v => v
  | .data i => d i
  | .active i => x i
  | .add a b => eval d x a + eval d x b
  | .mul a b => eval d x a * eval d x b
  | .neg a => -eval d x a

def residualEval (x : Nat → K) : Residual K → K
  | .lit v => v
  | .active i => x i
  | .add a b => residualEval x a + residualEval x b
  | .mul a b => residualEval x a * residualEval x b
  | .neg a => -residualEval x a

def smartAdd : Residual K → Residual K → Residual K
  | .lit a,.lit b => .lit (a+b)
  | a,b => .add a b

def smartMul : Residual K → Residual K → Residual K
  | .lit a,.lit b => .lit (a*b)
  | a,b => .mul a b

def smartNeg : Residual K → Residual K
  | .lit a => .lit (-a)
  | a => .neg a

private theorem smart_add_sound (x : Nat → K) (a b : Residual K) :
    residualEval x (smartAdd a b) = residualEval x a + residualEval x b := by cases a <;> cases b <;> rfl
private theorem smart_mul_sound (x : Nat → K) (a b : Residual K) :
    residualEval x (smartMul a b) = residualEval x a * residualEval x b := by cases a <;> cases b <;> rfl
private theorem smart_neg_sound (x : Nat → K) (a : Residual K) :
    residualEval x (smartNeg a) = -residualEval x a := by cases a <;> rfl

/-- Partial evaluation never receives an active environment. All entirely
fixed subtrees are replaced by materialized scalar literals. -/
def stage (d : Nat → K) : Coeff K → Residual K
  | .lit v => .lit v
  | .data i => .lit (d i)
  | .active i => .active i
  | .add a b => smartAdd (stage d a) (stage d b)
  | .mul a b => smartMul (stage d a) (stage d b)
  | .neg a => smartNeg (stage d a)

theorem stage_sound (d x : Nat → K) (e : Coeff K) : residualEval x (stage d e) = eval d x e := by
  induction e <;> simp_all [stage, eval, residualEval, smart_add_sound, smart_mul_sound, smart_neg_sound]

omit [Field K] in
def fixed : Coeff K → Bool
  | .lit _ | .data _ => true
  | .active _ => false
  | .add a b | .mul a b => fixed a && fixed b
  | .neg a => fixed a

/-- The conservative dependency analysis is sufficient for complete folding
of fixed expressions; active expressions that cancel may remain residual. -/
theorem fixed_folds (d : Nat → K) (e : Coeff K) (h : fixed e = true) :
    ∃ v, stage d e = .lit v := by
  induction e with
  | lit v => exact ⟨v,rfl⟩
  | data i => exact ⟨d i,rfl⟩
  | active i => simp [fixed] at h
  | add a b ha hb =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,hu⟩ := ha h1
    obtain ⟨v,hv⟩ := hb h2
    exact ⟨u+v,by simp [stage,hu,hv,smartAdd]⟩
  | mul a b ha hb =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,hu⟩ := ha h1
    obtain ⟨v,hv⟩ := hb h2
    exact ⟨u*v,by simp [stage,hu,hv,smartMul]⟩
  | neg a ha =>
    obtain ⟨u,hu⟩ := ha h
    exact ⟨-u,by simp [stage,hu,smartNeg]⟩

theorem fixed_independent (d x y : Nat → K) (e : Coeff K) (h : fixed e = true) :
    eval d x e = eval d y e := by
  obtain ⟨v,hv⟩ := fixed_folds d e h
  rw [← stage_sound d x e, ← stage_sound d y e, hv]
  rfl

variable {m n : Nat}

abbrev Staged (K : Type) (m n : Nat) := Vector (Vector (Residual K) n) m

def stageMatrix (d : Nat → K) (a : Fin m → Fin n → Coeff K) : Staged K m n :=
  Vector.ofFn fun i => Vector.ofFn fun j => stage d (a i j)

def matrix (p : Staged K m n) (x : Nat → K) : Matrix (Fin m) (Fin n) K := fun i j =>
  residualEval x ((p.get i).get j)

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem stage_matrix_sound (d x : Nat → K) (a : Fin m → Fin n → Coeff K) :
    matrix (stageMatrix d a) x = fun i j => eval d x (a i j) := by
  ext i j
  simp only [matrix,stageMatrix,get_ofFn',stage_sound]

omit [Field K] in
def isLit : Residual K → Bool
  | .lit _ => true
  | _ => false

omit [Field K] in
def allFixed (p : Staged K m n) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => isLit ((p.get i).get j)

theorem staged_independent (p : Staged K m n) (h : allFixed p = true) (x y : Nat → K) :
    matrix p x = matrix p y := by
  simp only [allFixed,List.all_eq_true,List.mem_finRange,forall_const] at h
  ext i j
  have hi := h i j
  unfold matrix
  cases he : (p.get i).get j <;> simp [he,isLit] at hi; simp [residualEval]

/-- The fixed compiler is called only when every staged entry is a literal.
In particular, no active matrix is specialized using its value at zero. -/
def prepareFixed [DecidableEq K] (budget ww sw : Nat) (p : Staged K m n) :
    Option (FixedCompiler.Certified (matrix p (fun _ => 0))) :=
  if allFixed p then (FixedCompiler.select budget ww sw (matrix p (fun _ => 0))).map (·.plan) else none

theorem prepared_all_inputs [DecidableEq K] (budget ww sw : Nat) (p : Staged K m n)
    (c : FixedCompiler.Certified (matrix p (fun _ => 0))) (h : prepareFixed budget ww sw p = some c)
    (x : Nat → K) (v : Vector K n) (w : Vector K m) :
    (FixedCompiler.run c.kernel v).get = (matrix p x).mulVec v.get ∧
    (FixedCompiler.reverse c.kernel w).get = (matrix p x).transpose.mulVec w.get := by
  unfold prepareFixed at h
  split at h
  next hf => rw [staged_independent p hf x (fun _ => 0)]; exact ⟨c.primal v,c.adjoint w⟩
  next => contradiction

/-- Equality as functions of every active input gives a genuine classical
first derivative preservation result, not a sampled equality claim. -/
theorem stage_derivative (d : Nat → Real) (x : Real → Nat → Real) (e : Coeff Real) (t : Real) :
    deriv (fun s => residualEval (x s) (stage d e)) t = deriv (fun s => eval d (x s) e) t := by
  congr 1
  funext s
  exact stage_sound d (x s) e

#eval do
  let e : Coeff ℚ := .mul (.add (.data 0) (.lit 2)) (.active 0)
  let p := stage (fun _ => 3) e
  unless residualEval (fun _ => 4) p == 20 && residualEval (fun _ => 6) p == 30 do
    throw (IO.userError "active staging")
  let a : Fin 2 → Fin 2 → Coeff ℚ := fun i j => if i = j then .data i.val else .lit 0
  let fixedP := stageMatrix (fun i => (i : ℚ)+1) a
  unless (prepareFixed 1 1 1 fixedP).isSome do throw (IO.userError "fixed compile refused")
  let b : Fin 2 → Fin 2 → Coeff ℚ := fun i j => if i = j then .active i.val else .lit 0
  unless (prepareFixed 1 1 1 (stageMatrix (fun _ => 1) b)).isNone do
    throw (IO.userError "unsound active specialization")
  IO.println "PASS fixed/active staging and safe specialization fixtures"

end AxiomADResearch.Staging
