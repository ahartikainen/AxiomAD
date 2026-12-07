import UnifiedCompiler
import CompilerScalarLaws

namespace AxiomADResearch.CompilerDAG

open UnifiedDAG
open OperatorJet (Jet Curve jetAdd vmap)
open CompilerScalar (Laws Unary)

/-- Extend the SAME typed register language and matrix compiler. Matrix
kernels are still prepared with the certified fixed/active recognizer. -/
inductive Kernel (M : Nat → Nat → Type) : Nat → Nat → Type where
  | matrix {m n} (a : M m n) : Kernel M m n
  | unary (u : Unary) (n : Nat) : Kernel M n n
  | sum (n : Nat) : Kernel M 1 n
  | copy (n : Nat) : Kernel M n n

abbrev SourceKernel (K : Type) := Kernel (fun m n => Fin m → Fin n → Staging.Coeff K)
abbrev PreparedKernel (K : Type) := Kernel (MixedOperator.Plan K)
abbrev Source (K : Type) := Program (SourceKernel K)
abbrev Prepared (K : Type) := Program (PreparedKernel K)

variable {K : Type} [Field K] {M N : Nat → Nat → Type}

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def mapKernel (f : {m n : Nat} → M m n → N m n) : Kernel M m n → Kernel N m n
  | .matrix a => .matrix (f a)
  | .unary u n => .unary u n
  | .sum n => .sum n
  | .copy n => .copy n

def vsum (v : Vector K n) : K := ((List.finRange n).map v.get).sum

def sumJet (v : Vector (Jet K) n) : Jet K :=
  ⟨vsum (vmap Jet.value v),vsum (vmap Jet.first v),vsum (vmap Jet.second v)⟩

/-- Generic lifted action on the extended kernels. -/
def action (mat : Action M α) (un : Unary → α → α) (reduce : {n : Nat} → Vector α n → α) :
    Action (Kernel M) α
  | _,_,.matrix a,v => mat a v
  | _,_,.unary u _,v => vmap (un u) v
  | _,_,.sum _,v => Vector.ofFn fun _ => reduce v
  | _,_,.copy _,v => v

def referenceAction (l : Laws K) (d x : Nat → K) : Action (SourceKernel K) K :=
  action (fun a v => MixedOperator.reference d a x v) (CompilerScalar.value l) vsum

def referenceJetAction (l : Laws K) (d : Nat → K) (x : Nat → Jet K) : Action (SourceKernel K) (Jet K) :=
  action (fun a v => MixedOperator.referenceJet d a x v) (CompilerScalar.jet l) sumJet

def primalAction (l : Laws K) (x : Nat → K) : Action (PreparedKernel K) K :=
  action (fun a v => MixedOperator.run a x v) (CompilerScalar.value l) vsum

def jetAction (l : Laws K) (x : Nat → Jet K) : Action (PreparedKernel K) (Jet K) :=
  action (fun a v => MixedOperator.runJet a x v) (CompilerScalar.jet l) sumJet

def prepare [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (p : Source K Γ n) : Prepared K Γ n :=
  mapProgram (mapKernel (fun a => MixedOperator.compile budget ww sw d a)) p

def run (l : Laws K) (x : Nat → K) (p : Prepared K Γ n) (e : Env K Γ) : Vector K n :=
  execute (primalAction l x) (·+·) p e

def runJet (l : Laws K) (x : Nat → Jet K) (p : Prepared K Γ n) (e : Env (Jet K) Γ) : Vector (Jet K) n :=
  execute (jetAction l x) jetAdd p e

theorem prepare_value [DecidableEq K] (l : Laws K) (budget ww sw : Nat) (d x : Nat → K)
    (p : Source K Γ n) (e : Env K Γ) :
    run l x (prepare budget ww sw d p) e = execute (referenceAction l d x) (·+·) p e := by
  apply map_execute
  intro m n a v
  cases a with
  | matrix a => exact MixedOperator.compile_primal_sound budget ww sw d a x v
  | unary u n => rfl
  | sum n => rfl
  | copy n => rfl

theorem prepare_jet [DecidableEq K] (l : Laws K) (budget ww sw : Nat) (d : Nat → K) (x : Nat → Jet K)
    (p : Source K Γ n) (e : Env (Jet K) Γ) :
    runJet l x (prepare budget ww sw d p) e = execute (referenceJetAction l d x) jetAdd p e := by
  apply map_execute
  intro m n a v
  cases a with
  | matrix a => exact MixedOperator.compile_jet_sound budget ww sw d a x v
  | unary u n => rfl
  | sum n => rfl
  | copy n => rfl

theorem action_jet_value (l : Laws K) (x : Nat → Jet K) (a : PreparedKernel K m n) (v : Vector (Jet K) n) :
    vmap Jet.value (jetAction l x a v) = primalAction l (fun i => (x i).value) a (vmap Jet.value v) := by
  cases a with
  | matrix a => exact MixedOperator.jet_primal a x v
  | unary u n =>
    apply Vector.ext; intro i hi
    change (vmap Jet.value (vmap (CompilerScalar.jet l u) v)).get ⟨i,hi⟩ =
      (vmap (CompilerScalar.value l u) (vmap Jet.value v)).get ⟨i,hi⟩
    simp only [OperatorJet.vmap_get,CompilerScalar.jet_value]
  | sum n =>
    apply Vector.ext; intro i hi
    change (vmap Jet.value (Vector.ofFn fun _ : Fin 1 => sumJet v)).get ⟨i,hi⟩ =
      (Vector.ofFn fun _ : Fin 1 => vsum (vmap Jet.value v)).get ⟨i,hi⟩
    simp only [OperatorJet.vmap_get,get_ofFn',sumJet]
  | copy n => rfl

theorem run_jet_value (l : Laws K) (x : Nat → Jet K) (p : Prepared K Γ n) (e : Env (Jet K) Γ) :
    vmap Jet.value (runJet l x p e) = run l (fun i => (x i).value) p (e.map Jet.value) :=
  execute_map_values Jet.value _ _ _ _ (action_jet_value l x) (fun _ _ => rfl) p e

/-- Domain checks depend on the *actual inputs* of nonlinear nodes. All
instructions are checked, including unused partial operations. -/
def accepts (l : Laws K) (a : Kernel M m n) (v : Vector K n) : Bool :=
  match a with
  | .unary u k => (List.finRange k).all fun i => CompilerScalar.accept l u (v.get i)
  | _ => true

abbrev Guard (M : Nat → Nat → Type) (α : Type) := {m n : Nat} → M m n → Vector α n → Bool

def instrGuard (guard : Guard M α) (e : Env α Γ) : Instr M Γ n → Bool
  | .apply a r => guard a (e.get r)
  | .add _ _ => true

/-- Checked execution is distinct from the total mathematical interpretation.
It returns `none` on a failed domain and does not evaluate that operation. -/
def checked (act : Action M α) (add : α → α → α) (guard : Guard M α) :
    Program M Γ n → Env α Γ → Option (Vector α n)
  | .output r,e => some (e.get r)
  | .bind i p,e => if instrGuard guard e i then checked act add guard p (.cons (i.eval act add e) e) else none

def admissible (act : Action M α) (add : α → α → α) (guard : Guard M α) :
    Program M Γ n → Env α Γ → Prop
  | .output _,_ => True
  | .bind i p,e => instrGuard guard e i = true ∧ admissible act add guard p (.cons (i.eval act add e) e)

theorem checked_sound (act : Action M α) (add : α → α → α) (guard : Guard M α)
    (p : Program M Γ n) (e : Env α Γ) :
    checked act add guard p e = some (execute act add p e) ↔ admissible act add guard p e := by
  induction p with
  | output r => simp [checked,execute,admissible]
  | bind i p ih =>
    cases h : instrGuard guard e i <;> simp [checked,execute,admissible,h,ih]

theorem checked_result (act : Action M α) (add : α → α → α) (guard : Guard M α)
    (p : Program M Γ n) (e : Env α Γ) (y : Vector α n)
    (h : checked act add guard p e = some y) :
    y = execute act add p e ∧ admissible act add guard p e := by
  induction p with
  | output r => simp_all [checked,execute,admissible,eq_comm]
  | bind i p ih =>
    cases hg : instrGuard guard e i <;> simp only [checked,hg,Bool.false_eq_true,ite_false,ite_true,reduceCtorEq] at h
    have hs := ih _ _ h
    exact ⟨hs.1,⟨hg,hs.2⟩⟩

/-- Compile from the source with the same guard behavior: neither a fixed
matrix optimization nor a shape-preserving kernel map changes domain checks. -/
theorem map_checked (f : {m n : Nat} → M m n → N m n)
    (act : Action M α) (act' : Action N α) (add : α → α → α)
    (g : Guard M α) (g' : Guard N α)
    (ha : ∀ {m n} (a : M m n) (v : Vector α n), act' (f a) v = act a v)
    (hg : ∀ {m n} (a : M m n) (v : Vector α n), g' (f a) v = g a v)
    (p : Program M Γ k) (e : Env α Γ) :
    checked act' add g' (mapProgram f p) e = checked act add g p e := by
  induction p with
  | output r => rfl
  | bind i p ih =>
    simp only [mapProgram,checked]
    cases i with
    | add r s => simp only [Instr.map,instrGuard,Instr.eval,ite_true,ih]
    | apply a r =>
      simp only [Instr.map,instrGuard,Instr.eval,ha,hg,ih]
      rfl

def valueChecked (l : Laws K) (x : Nat → K) (p : Prepared K Γ n) (e : Env K Γ) : Option (Vector K n) :=
  checked (primalAction l x) (·+·) (accepts l) p e

def jetChecked (l : Laws K) (x : Nat → Jet K) (p : Prepared K Γ n) (e : Env (Jet K) Γ) : Option (Vector (Jet K) n) :=
  checked (jetAction l x) jetAdd (fun a v => accepts l a (vmap Jet.value v)) p e

theorem checked_prepare [DecidableEq K] (l : Laws K) (budget ww sw : Nat) (d x : Nat → K)
    (p : Source K Γ n) (e : Env K Γ) :
    valueChecked l x (prepare budget ww sw d p) e = checked (referenceAction l d x) (·+·) (accepts l) p e := by
  apply map_checked
  · intro m n a v
    cases a with
    | matrix a => exact MixedOperator.compile_primal_sound budget ww sw d a x v
    | unary u n => rfl
    | sum n => rfl
    | copy n => rfl
  · intro m n a v; cases a <;> rfl

/-- The jet guard uses precisely the primal component. A successful jet
therefore implies a successful primal with the same value; failure propagates. -/
theorem checked_projection (f : α → β) (act : Action M α) (act' : Action M β)
    (add : α → α → α) (add' : β → β → β) (guard' : Guard M β)
    (ha : ∀ {m n} (a : M m n) (v : Vector α n), vmap f (act a v) = act' a (vmap f v))
    (hb : ∀ a b, f (add a b) = add' (f a) (f b))
    (p : Program M Γ n) (e : Env α Γ) :
    (checked act add (fun a v => guard' a (vmap f v)) p e).map (vmap f) =
      checked act' add' guard' p (e.map f) := by
  induction p with
  | output r => simp [checked]
  | bind i p ih =>
    simp only [checked]
    cases i with
    | add r s => simp only [instrGuard,ite_true,ih,Env.map,Instr.eval,map_addVec f add add' hb,env_map_get]
    | apply a r =>
      cases h : guard' a (vmap f (e.get r)) <;>
        simp [instrGuard,env_map_get,Instr.eval,h,ih,Env.map,ha]

theorem checked_jet_value (l : Laws K) (x : Nat → Jet K) (p : Prepared K Γ n) (e : Env (Jet K) Γ) :
    (jetChecked l x p e).map (vmap Jet.value) = valueChecked l (fun i => (x i).value) p (e.map Jet.value) :=
  checked_projection Jet.value _ _ _ _ _ (action_jet_value l x) (fun _ _ => rfl) p e

/-- A real, mixed-coefficient matrix is followed by a nonlinear operation
and sum reduction, with a duplicated nonlinear node for the CSE tests. -/
def nonlinearFixture : Source ℚ [2] 1 :=
  let a : Fin 2 → Fin 2 → Staging.Coeff ℚ := fun i j =>
    if i = j then .active i.val else .data 0
  .bind (.apply (.matrix a) .here)
    (.bind (.apply (.unary .square 2) .here)
      (.bind (.apply (.unary .square 2) (.there .here))
        (.bind (.add .here (.there .here)) (.bind (.apply (.sum 2) .here) (.output .here)))))

#eval do
  let p := prepare 2 1 1 (fun _ => 1) nonlinearFixture
  let x : Nat → Jet ℚ := fun i => ⟨i+2,1,0⟩
  let e := Env.cons (Vector.ofFn fun i : Fin 2 => (⟨i.val+1,0,0⟩ : Jet ℚ)) Env.nil
  let some q := jetChecked CompilerScalar.rational x p e | throw (IO.userError "nonlinear fixture failed")
  unless (q.get 0).value == 130 && (q.get 0).first == 72 && (q.get 0).second == 20 do
    throw (IO.userError s!"nonlinear fixture result {repr (q.get 0)}")
  let bad : Source ℚ [1] 1 := .bind (.apply (.unary .inv 1) .here) (.output (.there .here))
  let z : Env ℚ [1] := .cons #v[0] .nil
  unless (valueChecked CompilerScalar.rational (fun _ => 0) (prepare 1 1 1 (fun _ => 0) bad) z).isNone do
    throw (IO.userError "dead invalid inverse was accepted")
  IO.println "PASS extended checked nonlinear DAG fixtures"

end AxiomADResearch.CompilerDAG
