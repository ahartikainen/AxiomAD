import CompilerMatrixTangents
import CompilerCSE

namespace AxiomADResearch.CompilerReverse

open UnifiedDAG
open CompilerDAG (Kernel PreparedKernel)
open OperatorJet (Jet jetAdd vmap)
open CompilerScalar (Laws)
open CompilerMatrixTangents (project)
open MixedPullback (Gradient pair)
open UnifiedReverse (Result inner envPair head tail)
variable {K : Type} [Field K] {M : Nat → Nat → Type}

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def zeroWith (z : α) : (Γ : List Nat) → Env α Γ
  | [] => .nil
  | n::Γ => .cons (Vector.ofFn (fun _ : Fin n => z)) (zeroWith z Γ)

def addAtWith (add : α → α → α) : Env α Γ → Ref Γ n → Vector α n → Env α Γ
  | .cons v e,.here,w => .cons (addVec add v w) e
  | .cons v e,.there r,w => .cons v (addAtWith add e r w)

theorem zero_with_scalar (Γ : List Nat) : zeroWith (0 : K) Γ = UnifiedReverse.zeroEnv Γ := by
  induction Γ <;> simp_all [zeroWith,UnifiedReverse.zeroEnv]

theorem add_at_scalar (g : Env K Γ) (r : Ref Γ n) (w : Vector K n) :
    addAtWith (·+·) g r w = UnifiedReverse.addAt g r w := by
  induction r with
  | here => cases g; rfl
  | there r ih => cases g; simp only [addAtWith,UnifiedReverse.addAt,ih]

theorem map_zero (f : α → β) (z : α) (Γ : List Nat) :
    (zeroWith z Γ).map f = zeroWith (f z) Γ := by
  induction Γ with
  | nil => rfl
  | cons n Γ ih =>
    simp only [zeroWith,Env.map,ih]
    congr 1
    apply Vector.ext; intro i hi
    change (vmap f (Vector.ofFn fun _ : Fin n => z)).get ⟨i,hi⟩ = _
    simp [get_ofFn']

theorem map_add_at (f : α → β) (add : α → α → α) (add' : β → β → β)
    (h : ∀ a b, f (add a b) = add' (f a) (f b)) (g : Env α Γ) (r : Ref Γ n) (w : Vector α n) :
    (addAtWith add g r w).map f = addAtWith add' (g.map f) r (vmap f w) := by
  induction r with
  | here => cases g; simp only [addAtWith,Env.map,map_addVec f add add' h]
  | there r ih => cases g; simp only [addAtWith,Env.map,ih]

theorem map_head (f : α → β) (e : Env α (n::Γ)) : head (e.map f) = vmap f (head e) := by cases e; rfl
theorem map_tail (f : α → β) (e : Env α (n::Γ)) : tail (e.map f) = (tail e).map f := by cases e; rfl

abbrev Pull (M : Nat → Nat → Type) (α : Type) :=
  {m n : Nat} → M m n → Vector α n → Vector α m → Vector α n × Gradient α

def pullback (l : Laws K) (x : Nat → K) : Pull (PreparedKernel K) K
  | _,_,.matrix a,v,w => (MixedOperator.reverse a x w,MixedPullback.parameters a x v w)
  | _,_,.unary u _,v,w => (Vector.ofFn fun j => CompilerScalar.pull l u (v.get j) (w.get j),[])
  | _,_,.sum n,_,w => (Vector.ofFn fun _ : Fin n => w.get 0,[])
  | _,_,.copy _,_,w => (w,[])

/-- The first component of these reverse jets is the tangent of the
cotangent. Their second component is unused; no third derivative is claimed. -/
def pullbackJet (l : Laws K) (x : Nat → Jet K) : Pull (PreparedKernel K) (Jet K)
  | _,_,.matrix a,v,w => (CompilerMatrixTangents.reverseJet a x w,CompilerMatrixTangents.parametersJet a x v w)
  | _,_,.unary u _,v,w => (Vector.ofFn fun j =>
      ⟨CompilerScalar.pull l u (v.get j).value (w.get j).value,
       CompilerScalar.pullTangent l u (v.get j) (w.get j),0⟩,[])
  | _,_,.sum n,_,w => (Vector.ofFn fun _ : Fin n => w.get 0,[])
  | _,_,.copy _,_,w => (w,[])

def backStep (pull : Pull M α) (add : α → α → α) (e : Env α Γ) (i : Instr M Γ m)
    (r : Result α (m::Γ) n) : Result α Γ n :=
  let w := head r.inputs
  let rest := tail r.inputs
  match i with
  | .apply a ref =>
    let (b,g) := pull a (e.get ref) w
    ⟨r.output,addAtWith add rest ref b,r.params++g⟩
  | .add a b => ⟨r.output,addAtWith add (addAtWith add rest a w) b w,r.params⟩

/-- The same reverse interpreter handles primal scalars and dual-valued
cotangents; accumulation at shared registers is identical in both modes. -/
def runGeneric (act : Action M α) (pull : Pull M α) (add : α → α → α) (z : α) :
    Program M Γ n → Env α Γ → Vector α n → Result α Γ n
  | .output r,e,w => ⟨e.get r,addAtWith add (zeroWith z _) r w,[]⟩
  | .bind i p,e,w =>
    let v := i.eval act add e
    backStep pull add e i (runGeneric act pull add z p (.cons v e) w)

def run (l : Laws K) (x : Nat → K) (p : CompilerDAG.Prepared K Γ n) (e : Env K Γ) (w : Vector K n) : Result K Γ n :=
  runGeneric (CompilerDAG.primalAction l x) (pullback l x) (·+·) 0 p e w

def mixed (l : Laws K) (x : Nat → Jet K) (p : CompilerDAG.Prepared K Γ n) (e : Env (Jet K) Γ) (w : Vector (Jet K) n) : Result (Jet K) Γ n :=
  runGeneric (CompilerDAG.jetAction l x) (pullbackJet l x) jetAdd (MixedOperator.constant 0) p e w

theorem run_output (act : Action M α) (pull : Pull M α) (add : α → α → α) (z : α)
    (p : Program M Γ n) (e : Env α Γ) (w : Vector α n) :
    (runGeneric act pull add z p e w).output = execute act add p e := by
  induction p with
  | output r => rfl
  | bind i p ih =>
    simp only [runGeneric,execute]
    cases i <;> exact ih _ w

def projectResult (f : α → β) (r : Result α Γ n) : Result β Γ n :=
  ⟨vmap f r.output,r.inputs.map f,project f r.params⟩

theorem pull_jet_primal (l : Laws K) (x : Nat → Jet K) (a : PreparedKernel K m n)
    (v : Vector (Jet K) n) (w : Vector (Jet K) m) :
    (vmap Jet.value (pullbackJet l x a v w).1,project Jet.value (pullbackJet l x a v w).2) =
      pullback l (fun i => (x i).value) a (vmap Jet.value v) (vmap Jet.value w) := by
  cases a with
  | matrix a => simp only [pullbackJet,pullback,CompilerMatrixTangents.reverse_jet_primal,CompilerMatrixTangents.parameters_jet_primal]
  | copy n => rfl
  | unary u n =>
    simp only [pullbackJet,pullback]
    congr 1
    apply Vector.ext; intro j hj
    change (vmap Jet.value (Vector.ofFn fun i => (⟨CompilerScalar.pull l u (v.get i).value (w.get i).value,
      CompilerScalar.pullTangent l u (v.get i) (w.get i),0⟩ : Jet K))).get ⟨j,hj⟩ = _
    simp [get_ofFn']
  | sum n =>
    simp only [pullbackJet,pullback]
    congr 1
    apply Vector.ext; intro j hj
    change (vmap Jet.value (Vector.ofFn fun _ : Fin n => w.get 0)).get ⟨j,hj⟩ = _
    simp [get_ofFn']

theorem step_projection (f : α → β) (pull : Pull M α) (pull' : Pull M β)
    (add : α → α → α) (add' : β → β → β)
    (hp : ∀ {m n} (a : M m n) (v : Vector α n) (w : Vector α m),
      (vmap f (pull a v w).1,project f (pull a v w).2) = pull' a (vmap f v) (vmap f w))
    (ha : ∀ a b, f (add a b) = add' (f a) (f b))
    (e : Env α Γ) (i : Instr M Γ m) (r : Result α (m::Γ) n) :
    projectResult f (backStep pull add e i r) = backStep pull' add' (e.map f) i (projectResult f r) := by
  cases i with
  | add a b => simp only [backStep,projectResult,map_add_at f add add' ha,map_head,map_tail]
  | apply a ref =>
    have h := hp a (e.get ref) (head r.inputs)
    simp only [backStep,projectResult,map_add_at f add add' ha,map_head,map_tail,env_map_get,CompilerMatrixTangents.project_append]
    rw [← h]

theorem instr_projection (f : α → β) (act : Action M α) (act' : Action M β)
    (add : α → α → α) (add' : β → β → β)
    (ha : ∀ {m n} (a : M m n) (v : Vector α n), vmap f (act a v) = act' a (vmap f v))
    (hb : ∀ a b, f (add a b) = add' (f a) (f b)) (i : Instr M Γ m) (e : Env α Γ) :
    vmap f (i.eval act add e) = i.eval act' add' (e.map f) := by
  cases i with
  | apply a r => simp only [Instr.eval,ha,env_map_get]
  | add r s => simp only [Instr.eval,map_addVec f add add' hb,env_map_get]

theorem run_projection (f : α → β) (act : Action M α) (act' : Action M β)
    (pull : Pull M α) (pull' : Pull M β) (add : α → α → α) (add' : β → β → β) (z : α)
    (hp : ∀ {m n} (a : M m n) (v : Vector α n) (w : Vector α m),
      (vmap f (pull a v w).1,project f (pull a v w).2) = pull' a (vmap f v) (vmap f w))
    (ha : ∀ {m n} (a : M m n) (v : Vector α n), vmap f (act a v) = act' a (vmap f v))
    (hb : ∀ a b, f (add a b) = add' (f a) (f b))
    (p : Program M Γ n) (e : Env α Γ) (w : Vector α n) :
    projectResult f (runGeneric act pull add z p e w) = runGeneric act' pull' add' (f z) p (e.map f) (vmap f w) := by
  induction p with
  | output r => simp only [runGeneric,projectResult,env_map_get,map_add_at f add add' hb,map_zero,project,List.map_nil]
  | bind i p ih =>
    simp only [runGeneric,step_projection f pull pull' add add' hp hb,ih,Env.map,
      instr_projection f act act' add add' ha hb]

theorem mixed_primal (l : Laws K) (x : Nat → Jet K) (p : CompilerDAG.Prepared K Γ n) (e : Env (Jet K) Γ) (w : Vector (Jet K) n) :
    projectResult Jet.value (mixed l x p e w) = run l (fun i => (x i).value) p (e.map Jet.value) (vmap Jet.value w) :=
  run_projection Jet.value _ _ _ _ _ _ _ (pull_jet_primal l x) (CompilerDAG.action_jet_value l x) (fun _ _ => rfl) p e w

/-- A replay policy retains only the prefix generator between requested
checkpoints. This is an equality proof for recomputation; it does not assert
an allocator-level peak-memory bound for Lean's runtime. -/
def replay (act : Action M α) (pull : Pull M α) (add : α → α → α) (z : α) (interval : Nat) :
    Program M Γ n → (Unit → Env α Γ) → Vector α n → Nat → Result α Γ n
  | .output r,base,w,_ => ⟨(base ()).get r,addAtWith add (zeroWith z _) r w,[]⟩
  | .bind i p,base,w,left =>
    let next := fun () => let e := base (); Env.cons (i.eval act add e) e
    let r := if left ≤ 1 then
      let checkpoint := next ()
      replay act pull add z interval p (fun () => checkpoint) w interval
      else replay act pull add z interval p next w (left-1)
    backStep pull add (base ()) i r

theorem replay_sound (act : Action M α) (pull : Pull M α) (add : α → α → α) (z : α) (interval : Nat)
    (p : Program M Γ n) (base : Unit → Env α Γ) (w : Vector α n) (left : Nat) :
    replay act pull add z interval p base w left = runGeneric act pull add z p (base ()) w := by
  induction p generalizing left with
  | output r => rfl
  | bind i p ih =>
    simp only [replay,runGeneric]
    split <;> rw [ih]

/-- Local exact adjoint contract for the extended kernel. -/
def KernelValid (l : Laws K) (a : PreparedKernel K m n) : Prop :=
  ∀ (x : Nat → Jet K) (v : Vector (Jet K) n) (w : Vector K m),
    let p := pullback l (fun i => (x i).value) a (vmap Jet.value v) w
    inner w (vmap Jet.first (CompilerDAG.jetAction l x a v)) =
      inner p.1 (vmap Jet.first v) + pair p.2 (fun i => (x i).first)

private theorem list_sum_finset (f : Fin n → K) : ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem unary_valid (l : Laws K) (u : CompilerScalar.Unary) (n : Nat) : KernelValid l (.unary u n) := by
  intro x v w
  simp only [pullback,CompilerDAG.jetAction,CompilerDAG.action,inner,dotProduct,OperatorJet.vmap_get,get_ofFn',pair,List.map_nil,List.sum_nil,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  exact CompilerScalar.pull_pair l u (v.get i) (w.get i)

theorem sum_valid (l : Laws K) (n : Nat) : KernelValid l (.sum n) := by
  intro x v w
  simp only [pullback,CompilerDAG.jetAction,CompilerDAG.action,inner,dotProduct,OperatorJet.vmap_get,get_ofFn',
    pair,List.map_nil,List.sum_nil,add_zero,Fin.sum_univ_one,CompilerDAG.sumJet,CompilerDAG.vsum,list_sum_finset]
  rw [Finset.mul_sum]

theorem copy_valid (l : Laws K) (n : Nat) : KernelValid l (.copy n) := by
  intro x v w
  simp only [pullback,CompilerDAG.jetAction,CompilerDAG.action,pair,List.map_nil,List.sum_nil,add_zero]

def InstrValid (l : Laws K) : Instr (PreparedKernel K) Γ n → Prop
  | .apply a _ => KernelValid l a
  | .add _ _ => True

def Valid (l : Laws K) : CompilerDAG.Prepared K Γ n → Prop
  | .output _ => True
  | .bind i p => InstrValid l i ∧ Valid l p

theorem prepare_valid [DecidableEq K] (l : Laws K) (budget ww sw : Nat) (d : Nat → K) (p : CompilerDAG.Source K Γ n) :
    Valid l (CompilerDAG.prepare budget ww sw d p) := by
  induction p with
  | output r => trivial
  | bind i p ih =>
    refine ⟨?_,ih⟩
    cases i with
    | add r s => trivial
    | apply a r =>
      cases a with
      | matrix a => exact MixedPullback.compiled_pair budget ww sw d a
      | unary u _ => exact unary_valid l u _
      | sum _ => exact sum_valid l _
      | copy _ => exact copy_valid l _

theorem cse_valid (l : Laws K) (p : CompilerDAG.Prepared K Γ n) (hp : Valid l p) (memo : List (CompilerCSE.Entry (MixedOperator.Plan K) Γ)) :
    Valid l (CompilerCSE.pass memo p) := by
  induction p with
  | output r => trivial
  | bind i p ih =>
    refine ⟨?_,ih hp.2 (CompilerCSE.extend memo i)⟩
    cases h : CompilerCSE.lookup memo i with
    | none => simpa [CompilerCSE.choose,h] using hp.1
    | some r => simp only [CompilerCSE.choose,h]; exact copy_valid l _

private theorem env_pair_cons (a : Env K (n::Γ)) (v : Vector K n) (e : Env K Γ) :
    envPair a (.cons v e) = inner (head a) v + envPair (tail a) e := by cases a; rfl

private theorem step_pair (l : Laws K) (i : Instr (PreparedKernel K) Γ m) (hi : InstrValid l i)
    (x : Nat → Jet K) (e : Env (Jet K) Γ) (r : Result K (m::Γ) n) :
    let v := i.eval (CompilerDAG.jetAction l x) jetAdd e
    let b := backStep (pullback l (fun j => (x j).value)) (·+·) (e.map Jet.value) i r
    envPair r.inputs ((Env.cons v e).map Jet.first) + pair r.params (fun j => (x j).first) =
      envPair b.inputs (e.map Jet.first) + pair b.params (fun j => (x j).first) := by
  dsimp only
  rw [Env.map,env_pair_cons]
  cases i with
  | apply a ref =>
    simp only [Instr.eval,backStep,add_at_scalar,UnifiedReverse.add_at_pair,env_map_get,MixedPullback.pair_append]
    rw [hi x (e.get ref) (head r.inputs)]
    ring
  | add a b =>
    simp only [Instr.eval,backStep,add_at_scalar,UnifiedReverse.add_at_pair,env_map_get]
    rw [map_addVec Jet.first jetAdd (·+·) (fun _ _ => rfl),UnifiedReverse.inner_add_right]
    ring

/-- Whole-program reverse duality for all parameter and input directions. -/
theorem reverse_pairing (l : Laws K) (p : CompilerDAG.Prepared K Γ n) (hp : Valid l p)
    (x : Nat → Jet K) (e : Env (Jet K) Γ) (w : Vector K n) :
    let b := run l (fun i => (x i).value) p (e.map Jet.value) w
    inner w (vmap Jet.first (CompilerDAG.runJet l x p e)) =
      envPair b.inputs (e.map Jet.first) + pair b.params (fun i => (x i).first) := by
  induction p with
  | output r =>
    simp only [run,runGeneric,CompilerDAG.runJet,execute,add_at_scalar,zero_with_scalar,UnifiedReverse.add_at_pair,
      env_map_get,UnifiedReverse.env_zero_pair,zero_add,pair,List.map_nil,List.sum_nil,add_zero]
  | bind i p ih =>
    let v := i.eval (CompilerDAG.jetAction l x) jetAdd e
    let b := run l (fun j => (x j).value) p ((Env.cons v e).map Jet.value) w
    have hh := ih hp.2 (.cons v e) w
    have hs := step_pair l i hp.1 x e b
    have he : (Env.cons v e).map Jet.value = .cons
        (i.eval (CompilerDAG.primalAction l (fun j => (x j).value)) (·+·) (e.map Jet.value)) (e.map Jet.value) := by
      simp only [Env.map,v]
      congr 1
      exact instr_projection Jet.value (CompilerDAG.jetAction l x) (CompilerDAG.primalAction l (fun j => (x j).value)) jetAdd (·+·) (CompilerDAG.action_jet_value l x) (fun _ _ => rfl) i e
    dsimp only at hh hs ⊢
    unfold CompilerDAG.runJet at hh ⊢
    simp only [execute,run,runGeneric]
    change inner w (vmap Jet.first (execute _ jetAdd p (.cons v e))) = _
    rw [hh]
    exact hs.trans (by rw [show b = run l (fun j => (x j).value) p ((Env.cons v e).map Jet.value) w from rfl,he]; rfl)

#eval do
  let l := CompilerScalar.rational
  let p := CompilerCSE.optimize (CompilerDAG.prepare 2 1 1 (fun _ => 1) CompilerDAG.nonlinearFixture)
  let x : Nat → Jet ℚ := fun i => ⟨i+2,1,0⟩
  let e := Env.cons (Vector.ofFn fun i : Fin 2 => (⟨i.val+1,0,0⟩ : Jet ℚ)) Env.nil
  let w : Vector (Jet ℚ) 1 := #v[⟨1,0,0⟩]
  let b := mixed l x p e w
  unless (b.output.get 0).value == 130 && MixedPullback.atParam (project Jet.value b.params) 0 == 16 &&
      MixedPullback.atParam (project Jet.value b.params) 1 == 56 &&
      MixedPullback.atParam (project Jet.first b.params) 0 == 4 && MixedPullback.atParam (project Jet.first b.params) 1 == 16 do
    throw (IO.userError "nonlinear mixed reverse result")
  let r := replay (CompilerDAG.jetAction l x) (pullbackJet l x) jetAdd (MixedOperator.constant 0) 2 p (fun () => e) w 2
  unless (r.output.get 0).value == 130 && MixedPullback.atParam (project Jet.first r.params) 1 == 16 do
    throw (IO.userError "mixed replay result")
  IO.println "PASS extended reverse and mixed replay fixtures"

end AxiomADResearch.CompilerReverse
