import UnifiedOperatorDAG
import MixedOperatorPullback

namespace AxiomADResearch.UnifiedReverse

open UnifiedDAG
open OperatorJet (Jet jetAdd vmap)
open MixedPullback (Gradient pair)
variable {K : Type} [Field K]

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def inner (v w : Vector K n) : K := dotProduct v.get w.get

def zeroEnv : (Γ : List Nat) → Env K Γ
  | [] => .nil
  | n::Γ => .cons (Vector.ofFn (fun _ : Fin n => 0)) (zeroEnv Γ)

def addAt : Env K Γ → Ref Γ n → Vector K n → Env K Γ
  | .cons v e, .here, w => .cons (addVec (·+·) v w) e
  | .cons v e, .there r, w => .cons v (addAt e r w)

omit [Field K] in
def head : Env K (n::Γ) → Vector K n | .cons v _ => v
omit [Field K] in
def tail : Env K (n::Γ) → Env K Γ | .cons _ e => e

def envPair : Env K Γ → Env K Γ → K
  | .nil, .nil => 0
  | .cons v e, .cons w f => inner v w + envPair e f

private theorem env_pair_cons (a : Env K (n::Γ)) (v : Vector K n) (e : Env K Γ) :
    envPair a (.cons v e) = inner (head a) v + envPair (tail a) e := by cases a; rfl

theorem inner_add_left (a b w : Vector K n) : inner (addVec (·+·) a b) w = inner a w + inner b w := by
  have h : (addVec (·+·) a b).get = a.get + b.get := by funext i; simp only [addVec,get_ofFn',Pi.add_apply]
  rw [inner,h,add_dotProduct]
  rfl

theorem inner_add_right (a b w : Vector K n) : inner w (addVec (·+·) a b) = inner w a + inner w b := by
  have h : (addVec (·+·) a b).get = a.get + b.get := by funext i; simp only [addVec,get_ofFn',Pi.add_apply]
  rw [inner,h,dotProduct_add]
  rfl

theorem env_zero_pair (e : Env K Γ) : envPair (zeroEnv Γ) e = 0 := by
  induction e with
  | nil => rfl
  | cons v e ih =>
    simp only [zeroEnv,envPair,ih,add_zero,inner]
    simp [dotProduct,get_ofFn']

theorem add_at_pair (g e : Env K Γ) (r : Ref Γ n) (w : Vector K n) :
    envPair (addAt g r w) e = envPair g e + inner w (e.get r) := by
  induction r with
  | here => cases g; cases e; simp only [addAt,envPair,Env.get,inner_add_left]; ring
  | there r ih => cases g; cases e; simp only [addAt,envPair,Env.get,ih]; ring

structure Result (K : Type) (Γ : List Nat) (n : Nat) where
  output : Vector K n
  inputs : Env K Γ
  params : Gradient K

/-- The reverse sweep adds contributions to the original typed registers.
A shared intermediate has one cotangent assembled from every downstream
consumer before the producing instruction is traversed. -/
def backStep (x : Nat → K) (e : Env K Γ) (i : Instr (MixedOperator.Plan K) Γ m)
    (r : Result K (m::Γ) n) : Result K Γ n :=
  let w := head r.inputs
  let rest := tail r.inputs
  match i with
  | .apply a ref => ⟨r.output,addAt rest ref (MixedOperator.reverse a x w),
      r.params ++ MixedPullback.parameters a x (e.get ref) w⟩
  | .add a b => ⟨r.output,addAt (addAt rest a w) b w,r.params⟩

/-- Execute each forward node once and pull back the graph in reverse order.
This initial reverse implementation retains the full typed primal tape; the
forward-only liveness schedule is not used to drop needed reverse values. -/
def run (x : Nat → K) : Prepared K Γ n → Env K Γ → Vector K n → Result K Γ n
  | .output r, e, w => ⟨e.get r,addAt (zeroEnv _) r w,[]⟩
  | .bind i p, e, w =>
    let v := i.eval (fun a v => MixedOperator.run a x v) (·+·) e
    let r := run x p (.cons v e) w
    backStep x e i r

theorem run_output (x : Nat → K) (p : Prepared K Γ n) (e : Env K Γ) (w : Vector K n) :
    (run x p e w).output = UnifiedDAG.run p x e := by
  induction p with
  | output r => rfl
  | bind i p ih =>
    simp only [run,UnifiedDAG.run,execute]
    cases i <;> exact ih _ w

/-- Only the compiler-produced kernels are trusted to have a consistent
transpose and active coefficient representation. Arbitrarily constructed
raw kernel records are not asserted to be differentiable plans. -/
def KernelValid (a : MixedOperator.Plan K m n) : Prop :=
  ∀ (x : Nat → Jet K) (v : Vector (Jet K) n) (w : Vector K m),
    inner w (vmap Jet.first (MixedOperator.runJet a x v)) =
      inner (MixedOperator.reverse a (fun i => (x i).value) w) (vmap Jet.first v) +
      pair (MixedPullback.parameters a (fun i => (x i).value) (vmap Jet.value v) w) (fun i => (x i).first)

def InstrValid : Instr (MixedOperator.Plan K) Γ n → Prop
  | .apply a _ => KernelValid a
  | .add _ _ => True

def Valid : Prepared K Γ n → Prop
  | .output _ => True
  | .bind i p => InstrValid i ∧ Valid p

theorem prepared_valid [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (p : Source K Γ n) :
    Valid (prepare budget ww sw d p) := by
  induction p with
  | output r => trivial
  | bind i p ih =>
    refine ⟨?_,ih⟩
    cases i with
    | add r s => trivial
    | apply a r => exact MixedPullback.compiled_pair budget ww sw d a

theorem instr_primal (i : Instr (MixedOperator.Plan K) Γ m) (x : Nat → Jet K) (e : Env (Jet K) Γ) :
    vmap Jet.value (i.eval (fun a v => MixedOperator.runJet a x v) jetAdd e) =
      i.eval (fun a v => MixedOperator.run a (fun j => (x j).value) v) (·+·) (e.map Jet.value) := by
  cases i with
  | apply a r => simp only [Instr.eval,env_map_get,MixedOperator.jet_primal]
  | add r s => simp only [Instr.eval,env_map_get,map_addVec Jet.value jetAdd (·+·) (fun _ _ => rfl)]

private theorem step_pair (i : Instr (MixedOperator.Plan K) Γ m) (hi : InstrValid i)
    (x : Nat → Jet K) (e : Env (Jet K) Γ) (r : Result K (m::Γ) n) :
    let v := i.eval (fun a v => MixedOperator.runJet a x v) jetAdd e
    let b := backStep (fun j => (x j).value) (e.map Jet.value) i r
    envPair r.inputs ((Env.cons v e).map Jet.first) + pair r.params (fun j => (x j).first) =
      envPair b.inputs (e.map Jet.first) + pair b.params (fun j => (x j).first) := by
  dsimp only
  rw [Env.map,env_pair_cons]
  cases i with
  | apply a ref =>
    simp only [Instr.eval,backStep,add_at_pair,env_map_get,MixedPullback.pair_append]
    rw [hi (x := x) (v := e.get ref) (w := head r.inputs)]
    ring
  | add a b =>
    simp only [Instr.eval,backStep,add_at_pair,env_map_get]
    rw [map_addVec Jet.first jetAdd (·+·) (fun _ _ => rfl),inner_add_right]
    ring

/-- Whole-program reverse/forward duality. Both parameter and vector-input
seeds are included. The statement quantifies over every admissible graph,
seed, input value and input/parameter direction, including shared reads. -/
theorem reverse_pairing (p : Prepared K Γ n) (hp : Valid p)
    (x : Nat → Jet K) (e : Env (Jet K) Γ) (w : Vector K n) :
    let b := run (fun i => (x i).value) p (e.map Jet.value) w
    inner w (vmap Jet.first (UnifiedDAG.runJet p x e)) =
      envPair b.inputs (e.map Jet.first) + pair b.params (fun i => (x i).first) := by
  induction p with
  | output r =>
    simp only [run,UnifiedDAG.runJet,execute,add_at_pair,env_map_get,env_zero_pair,zero_add,MixedPullback.pair,List.map_nil,List.sum_nil,add_zero]
  | bind i p ih =>
    let v := i.eval (fun a v => MixedOperator.runJet a x v) jetAdd e
    let b := run (fun j => (x j).value) p ((Env.cons v e).map Jet.value) w
    have hh := ih hp.2 (.cons v e) w
    have hs := step_pair i hp.1 x e b
    have he : (Env.cons v e).map Jet.value = .cons
        (i.eval (fun a v => MixedOperator.run a (fun j => (x j).value) v) (·+·) (e.map Jet.value)) (e.map Jet.value) := by
      simp only [Env.map,v,instr_primal]
    dsimp only at hh hs ⊢
    unfold UnifiedDAG.runJet at hh ⊢
    simp only [execute,run]
    change inner w (vmap Jet.first (execute _ jetAdd p (.cons v e))) = _
    rw [hh]
    exact hs.trans (by rw [show b = run (fun j => (x j).value) p ((Env.cons v e).map Jet.value) w from rfl,he])

theorem compile_reverse [DecidableEq K] (budget ww sw : Nat) (d : Nat → K)
    (p : Source K Γ n) (x : Nat → Jet K) (e : Env (Jet K) Γ) (w : Vector K n) :
    let c := prepare budget ww sw d p
    let b := run (fun i => (x i).value) c (e.map Jet.value) w
    inner w (vmap Jet.first (referenceJet d x p e)) =
      envPair b.inputs (e.map Jet.first) + pair b.params (fun i => (x i).first) := by
  rw [← prepare_jet_sound budget ww sw]
  exact reverse_pairing _ (prepared_valid budget ww sw d p) x e w

#eval do
  let p := sharedFixture
  let d : Nat → ℚ := fun i => i+2
  let c := prepare 2 1 1 d p
  let x : Nat → Jet ℚ := fun i => ⟨i+3,i+1,0⟩
  let v : Vector (Jet ℚ) 2 := Vector.ofFn fun i => ⟨i.val+1,i.val+2,0⟩
  let e := Env.cons v Env.nil
  let w : Vector ℚ 3 := Vector.ofFn fun i => i.val+1
  let b := run (fun i => (x i).value) c (e.map Jet.value) w
  let q := referenceJet d x p e
  unless inner w (vmap Jet.first q) == envPair b.inputs (e.map Jet.first) + pair b.params (fun i => (x i).first) do
    throw (IO.userError "shared graph reverse duality")
  unless b.output.toList == (vmap Jet.value q).toList do throw (IO.userError "reverse output")
  -- Same input used twice: cotangents must add, not overwrite.
  let repeated : Source ℚ [2] 2 := .bind (.add .here .here) (.output .here)
  let b := run (fun _ => 0) (prepare 1 1 1 d repeated) (e.map Jet.value) (Vector.ofFn fun _ => 3)
  unless (b.inputs.get Ref.here).toList == [6,6] && b.params.isEmpty do
    throw (IO.userError "repeated register reverse")
  IO.println "PASS unified DAG reverse-mode fixtures"

end AxiomADResearch.UnifiedReverse
