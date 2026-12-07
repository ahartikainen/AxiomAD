import MixedOperatorKernel

namespace AxiomADResearch.UnifiedDAG

open OperatorJet (Jet jetAdd vmap)
open Staging (Coeff)

variable {M N : Nat → Nat → Type}

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

/-- A reference can only address an earlier register of exactly the right
shape. There is no unchecked dynamic index or possibility of a cycle. -/
inductive Ref : List Nat → Nat → Type where
  | here {n Γ} : Ref (n::Γ) n
  | there {m n Γ} : Ref Γ n → Ref (m::Γ) n

def Ref.depth : Ref Γ n → Nat
  | .here => 0
  | .there r => r.depth + 1

/-- Most recent register first. Inputs have the same statically checked
shape representation as intermediate results. -/
inductive Env (α : Type) : List Nat → Type where
  | nil : Env α []
  | cons {n Γ} (value : Vector α n) (rest : Env α Γ) : Env α (n::Γ)

def Env.get : Env α Γ → Ref Γ n → Vector α n
  | .cons v _, .here => v
  | .cons _ e, .there r => e.get r

def Env.map (f : α → β) : Env α Γ → Env β Γ
  | .nil => .nil
  | .cons v e => .cons (vmap f v) (e.map f)

@[simp] theorem env_map_get (f : α → β) (e : Env α Γ) (r : Ref Γ n) :
    (e.map f).get r = vmap f (e.get r) := by
  induction r with
  | here => cases e; rfl
  | there r ih => cases e; exact ih _

/-- Matrix kernels are abstract in the IR. Source kernels are symbolic
coefficient matrices; prepared kernels store the verified fixed/residual
representation. An instruction uses existing registers, not subtrees. -/
inductive Instr (M : Nat → Nat → Type) (Γ : List Nat) : Nat → Type where
  | apply {m n} (a : M m n) (r : Ref Γ n) : Instr M Γ m
  | add {n} (r s : Ref Γ n) : Instr M Γ n

inductive Program (M : Nat → Nat → Type) : List Nat → Nat → Type where
  | output {Γ n} (r : Ref Γ n) : Program M Γ n
  | bind {Γ m n} (i : Instr M Γ m) (next : Program M (m::Γ) n) : Program M Γ n

abbrev Source (K : Type) := Program (fun m n => Fin m → Fin n → Coeff K)
abbrev Prepared (K : Type) := Program (MixedOperator.Plan K)

abbrev Action (M : Nat → Nat → Type) (α : Type) :=
  {m n : Nat} → M m n → Vector α n → Vector α m

def addVec (add : α → α → α) (a b : Vector α n) : Vector α n :=
  Vector.ofFn fun i => add (a.get i) (b.get i)

def Instr.eval (act : Action M α) (add : α → α → α) (e : Env α Γ) : Instr M Γ n → Vector α n
  | .apply a r => act a (e.get r)
  | .add r s => addVec add (e.get r) (e.get s)

def execute (act : Action M α) (add : α → α → α) : Program M Γ n → Env α Γ → Vector α n
  | .output r, e => e.get r
  | .bind i p, e => let v := i.eval act add e; execute act add p (.cons v e)

/-- Generic kernel transformation. Shapes and the register-sharing graph
are preserved exactly, and kernels are prepared once, not on every run. -/
def Instr.map (f : {m n : Nat} → M m n → N m n) : Instr M Γ k → Instr N Γ k
  | .apply a r => .apply (f a) r
  | .add r s => .add r s

def mapProgram (f : {m n : Nat} → M m n → N m n) : Program M Γ k → Program N Γ k
  | .output r => .output r
  | .bind i p => .bind (i.map f) (mapProgram f p)

/-- Every local action-preserving compiler pass lifts to the entire DAG. -/
theorem map_execute (f : {m n : Nat} → M m n → N m n)
    (act : Action M α) (act' : Action N α) (add : α → α → α)
    (h : ∀ {m n} (a : M m n) (v : Vector α n), act' (f a) v = act a v)
    (p : Program M Γ k) (e : Env α Γ) : execute act' add (mapProgram f p) e = execute act add p e := by
  induction p with
  | output r => rfl
  | bind i p ih =>
    simp only [mapProgram,execute,ih]
    cases i with
    | apply a r => simp only [Instr.map,Instr.eval,h]
    | add r s => rfl

theorem map_addVec (f : α → β) (add : α → α → α) (add' : β → β → β)
    (h : ∀ a b, f (add a b) = add' (f a) (f b)) (a b : Vector α n) :
    vmap f (addVec add a b) = addVec add' (vmap f a) (vmap f b) := by
  apply Vector.ext; intro i hi
  change (vmap f (addVec add a b)).get ⟨i,hi⟩ = (addVec add' (vmap f a) (vmap f b)).get ⟨i,hi⟩
  simp only [OperatorJet.vmap_get,addVec,get_ofFn',h]

/-- Scalar homomorphisms also lift through a shared execution graph. This
is useful for primal projections and evaluation of derivative curves. -/
theorem execute_map_values (f : α → β) (act : Action M α) (act' : Action M β)
    (add : α → α → α) (add' : β → β → β)
    (ha : ∀ {m n} (a : M m n) (v : Vector α n), vmap f (act a v) = act' a (vmap f v))
    (hb : ∀ a b, f (add a b) = add' (f a) (f b))
    (p : Program M Γ k) (e : Env α Γ) :
    vmap f (execute act add p e) = execute act' add' p (e.map f) := by
  induction p with
  | output r => exact (env_map_get f e r).symm
  | bind i p ih =>
    simp only [execute,ih,Env.map]
    cases i with
    | apply a r => simp only [Instr.eval,ha,env_map_get]
    | add r s => simp only [Instr.eval,map_addVec f add add' hb,env_map_get]

def instructions : Program M Γ n → Nat
  | .output _ => 0
  | .bind _ p => 1 + instructions p

theorem map_instruction_count (f : {m n : Nat} → M m n → N m n) (p : Program M Γ k) :
    instructions (mapProgram f p) = instructions p := by
  induction p <;> simp_all [instructions,mapProgram]

variable {K : Type} [Field K]

def prepare [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (p : Source K Γ n) : Prepared K Γ n :=
  mapProgram (fun a => MixedOperator.compile budget ww sw d a) p

def reference (d x : Nat → K) (p : Source K Γ n) (e : Env K Γ) : Vector K n :=
  execute (fun a v => MixedOperator.reference d a x v) (·+·) p e

def referenceJet (d : Nat → K) (x : Nat → Jet K) (p : Source K Γ n) (e : Env (Jet K) Γ) : Vector (Jet K) n :=
  execute (fun a v => MixedOperator.referenceJet d a x v) jetAdd p e

def run (p : Prepared K Γ n) (x : Nat → K) (e : Env K Γ) : Vector K n :=
  execute (fun a v => MixedOperator.run a x v) (·+·) p e

def runJet (p : Prepared K Γ n) (x : Nat → Jet K) (e : Env (Jet K) Γ) : Vector (Jet K) n :=
  execute (fun a v => MixedOperator.runJet a x v) jetAdd p e

theorem prepare_sound [DecidableEq K] (budget ww sw : Nat) (d x : Nat → K)
    (p : Source K Γ n) (e : Env K Γ) : run (prepare budget ww sw d p) x e = reference d x p e :=
  map_execute _ _ _ _ (fun a v => MixedOperator.compile_primal_sound budget ww sw d a x v) p e

theorem prepare_jet_sound [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (x : Nat → Jet K)
    (p : Source K Γ n) (e : Env (Jet K) Γ) : runJet (prepare budget ww sw d p) x e = referenceJet d x p e :=
  map_execute _ _ _ _ (fun a v => MixedOperator.compile_jet_sound budget ww sw d a x v) p e

theorem run_jet_primal (p : Prepared K Γ n) (x : Nat → Jet K) (e : Env (Jet K) Γ) :
    vmap Jet.value (runJet p x e) = run p (fun i => (x i).value) (e.map Jet.value) :=
  execute_map_values Jet.value _ _ _ _ (fun a v => MixedOperator.jet_primal a x v) (fun _ _ => rfl) p e

/-- A rectangular shared graph: y=A v, z=B y, output z+y (B square).
The first matvec result is reused, not recomputed. -/
def sharedFixture : Source ℚ [2] 3 :=
  let a : Fin 3 → Fin 2 → Coeff ℚ := fun i j =>
    if i.val == j.val then .data i.val else .mul (.active j.val) (.lit (i.val+1))
  let b : Fin 3 → Fin 3 → Coeff ℚ := fun i j => if i = j then .active i.val else .lit 0
  .bind (.apply a .here) (.bind (.apply b .here) (.bind (.add .here (.there .here)) (.output .here)))

#eval do
  let p := sharedFixture
  let d : Nat → ℚ := fun i => i+2
  let c := prepare 2 1 1 d p
  unless instructions c == 3 do throw (IO.userError "graph was duplicated")
  let v : Vector (Jet ℚ) 2 := Vector.ofFn fun j => ⟨j.val+3,1,0⟩
  let e := Env.cons v Env.nil
  for k in [0,1,4,9] do
    let x : Nat → Jet ℚ := fun i => ⟨k+i,1,2⟩
    let y := runJet c x e
    let z := referenceJet d x p e
    unless (List.finRange 3).all (fun i => (y.get i).value == (z.get i).value &&
      (y.get i).first == (z.get i).first && (y.get i).second == (z.get i).second) do
      throw (IO.userError "shared compiled graph jet mismatch")
    let a := run c (fun i => (x i).value) (e.map Jet.value)
    unless (List.finRange 3).all (fun i => a.get i == (z.get i).value) do
      throw (IO.userError "shared compiled graph primal mismatch")
  IO.println "PASS unified shape-typed DAG fixtures"

end AxiomADResearch.UnifiedDAG
