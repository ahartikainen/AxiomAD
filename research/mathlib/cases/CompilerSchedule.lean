import CompilerMixedCalculus

namespace AxiomADResearch.CompilerSchedule

open UnifiedDAG
open UnifiedSchedule (Slots Schedule Agree reads oldKeys evalSlot eval_slot_sound trim_get slots_of_env)
open CompilerDAG (Kernel Guard instrGuard checked)
open OperatorJet (Jet jetAdd vmap)
variable {M : Nat → Nat → Type}

/-- All unary operations may have a guard. Retain their inputs even when
their outputs are dead. Other kernels have no domain checks in this IR. -/
def mustCheck : Instr (Kernel M) Γ n → Bool
  | .apply (.unary _ _) _ => true
  | _ => false

def need (i : Instr (Kernel M) Γ n) (after : List Nat) : Bool := decide (0 ∈ after) || mustCheck i

def before (i : Instr (Kernel M) Γ n) (after : List Nat) : List Nat :=
  oldKeys after ++ (if need i after then reads i else [])

def annotate : Program (Kernel M) Γ n → List Nat × Schedule (Kernel M) Γ n
  | .output r => ([r.depth],.output r)
  | .bind i p => let (ks,s) := annotate p; (before i ks,.step i ks s)

def guardSlot (g : Guard (Kernel M) α) (s : Slots α Γ) : Instr (Kernel M) Γ n → Option Bool
  | .apply (.unary u _) r => (s.get r).map (g (.unary u _))
  | _ => some true

def GuardTotal (g : Guard (Kernel M) α) : Prop :=
  ∀ {Γ n} (i : Instr (Kernel M) Γ n) (e : Env α Γ), mustCheck i = false → instrGuard g e i = true

theorem guard_sound (g : Guard (Kernel M) α) (hg : GuardTotal g) (s : Slots α Γ) (e : Env α Γ)
    (i : Instr (Kernel M) Γ n) (h : mustCheck i = true → Agree (reads i) s e) :
    guardSlot g s i = some (instrGuard g e i) := by
  cases i with
  | add r t => rfl
  | apply a r =>
    cases a with
    | unary u n => simp only [guardSlot,instrGuard,h rfl r (by simp [reads]),Option.map_some]
    | matrix | sum | copy =>
      rw [hg _ e rfl]; rfl

private theorem mem_old (after : List Nat) (k : Nat) : k ∈ oldKeys after ↔ k+1 ∈ after := by
  induction after with
  | nil => simp [oldKeys]
  | cons a rest ih => cases a <;> simp [oldKeys,← ih]

def execute (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α) :
    Schedule (Kernel M) Γ n → Slots α Γ → Option (Vector α n)
  | .output r,s => s.get r
  | .step i after p,s =>
    if guardSlot g s i = some true then
      let v := if 0 ∈ after then evalSlot act add s i else none
      execute act add g p (.cons v (s.trim (fun k => decide (k+1 ∈ after))))
    else none

/-- Guard-aware dead code elimination: rejected programs remain rejected.
Only the arithmetic of a dead operation may be skipped, not its domain check. -/
theorem execute_sound (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (hg : GuardTotal g) (p : Program (Kernel M) Γ n) (s : Slots α Γ) (e : Env α Γ)
    (h : Agree (annotate p).1 s e) : execute act add g (annotate p).2 s = checked act add g p e := by
  induction p with
  | output r => exact h r (by simp [annotate])
  | bind i p ih =>
    let after := (annotate p).1
    have hb : Agree (before i after) s e := h
    have hr : need i after = true → Agree (reads i) s e := by
      intro hn k r hread
      apply hb r
      exact List.mem_append_right _ (by simpa only [hn,ite_true] using hread)
    have hguard := guard_sound g hg s e i (fun hc => hr (by simp [need,hc]))
    simp only [annotate,execute,checked,hguard,Option.some.injEq]
    split
    · apply ih
      intro k r hm
      cases r with
      | here =>
        have hz : 0 ∈ after := hm
        simp only [Slots.get,Env.get,show 0 ∈ (annotate p).1 from hz,ite_true]
        exact eval_slot_sound act add s e i (hr (by simp [need,hz]))
      | there r =>
        have hm : r.depth + 1 ∈ (annotate p).1 := hm
        simp only [Slots.get,Env.get,trim_get,hm,decide_true,ite_true]
        exact hb r (List.mem_append_left _ ((mem_old after r.depth).mpr hm))
    · rfl

def run (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (p : List Nat × Schedule (Kernel M) Γ n) (e : Env α Γ) : Option (Vector α n) :=
  execute act add g p.2 ((Slots.ofEnv e).trim (fun k => decide (k ∈ p.1)))

theorem run_sound (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (hg : GuardTotal g) (p : Program (Kernel M) Γ n) (e : Env α Γ) :
    run act add g (annotate p) e = checked act add g p e := by
  apply execute_sound act add g hg
  intro k r hr
  simp [trim_get,hr]

variable {K : Type} [Field K]

omit [Field K] in
theorem primal_total (l : CompilerScalar.Laws K) : GuardTotal (M := M) (CompilerDAG.accepts l) := by
  intro Γ n i e h
  cases i with
  | add => rfl
  | apply a r => cases a <;> simp_all [mustCheck,instrGuard,CompilerDAG.accepts]

omit [Field K] in
theorem jet_total (l : CompilerScalar.Laws K) : GuardTotal (M := M) (fun a v => CompilerDAG.accepts l a (vmap Jet.value v)) := by
  intro Γ n i e h
  cases i with
  | add => rfl
  | apply a r => cases a <;> simp_all [mustCheck,instrGuard,CompilerDAG.accepts]

/-- Fixed compilation, global exact-key CSE and guard-aware liveness are
performed once. Every evaluation reuses the same mathematical program. -/
structure Executable (K : Type) (Γ : List Nat) (n : Nat) where
  program : CompilerDAG.Prepared K Γ n
  schedule : List Nat × Schedule (CompilerDAG.PreparedKernel K) Γ n
  schedule_eq : schedule = annotate program

def compile [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (p : CompilerDAG.Source K Γ n) : Executable K Γ n :=
  let q := CompilerCSE.optimize (CompilerDAG.prepare budget ww sw d p)
  ⟨q,annotate q,rfl⟩

def value (p : Executable K Γ n) (l : CompilerScalar.Laws K) (x : Nat → K) (e : Env K Γ) : Option (Vector K n) :=
  run (CompilerDAG.primalAction l x) (·+·) (CompilerDAG.accepts l) p.schedule e

def jet (p : Executable K Γ n) (l : CompilerScalar.Laws K) (x : Nat → Jet K) (e : Env (Jet K) Γ) : Option (Vector (Jet K) n) :=
  run (CompilerDAG.jetAction l x) jetAdd (fun a v => CompilerDAG.accepts l a (vmap Jet.value v)) p.schedule e

def valueVjp (p : Executable K Γ n) (l : CompilerScalar.Laws K) (x : Nat → K) (e : Env K Γ) (w : Vector K n) : Option (UnifiedReverse.Result K Γ n) :=
  (value p l x e).map fun _ => CompilerReverse.run l x p.program e w

def mixed (p : Executable K Γ n) (l : CompilerScalar.Laws K) (x : Nat → Jet K) (e : Env (Jet K) Γ) (w : Vector (Jet K) n) : Option (UnifiedReverse.Result (Jet K) Γ n) :=
  (jet p l x e).map fun _ => CompilerReverse.mixed l x p.program e w

def mixedReplay (p : Executable K Γ n) (l : CompilerScalar.Laws K) (x : Nat → Jet K) (e : Env (Jet K) Γ) (w : Vector (Jet K) n) (interval : Nat) : Option (UnifiedReverse.Result (Jet K) Γ n) :=
  (jet p l x e).map fun _ => CompilerReverse.replay (CompilerDAG.jetAction l x) (CompilerReverse.pullbackJet l x) jetAdd
    (MixedOperator.constant 0) interval p.program (fun () => e) w interval

theorem value_sound (p : Executable K Γ n) (l : CompilerScalar.Laws K) (x : Nat → K) (e : Env K Γ) :
    value p l x e = CompilerDAG.valueChecked l x p.program e := by
  rw [value,p.schedule_eq]; exact run_sound _ _ _ (primal_total l) _ _

theorem jet_sound (p : Executable K Γ n) (l : CompilerScalar.Laws K) (x : Nat → Jet K) (e : Env (Jet K) Γ) :
    jet p l x e = CompilerDAG.jetChecked l x p.program e := by
  rw [jet,p.schedule_eq]; exact run_sound _ _ _ (jet_total l) _ _

theorem compile_sound [DecidableEq K] (budget ww sw : Nat) (d x : Nat → K) (p : CompilerDAG.Source K Γ n)
    (l : CompilerScalar.Laws K) (e : Env K Γ) : value (compile budget ww sw d p) l x e =
      checked (CompilerDAG.referenceAction l d x) (·+·) (CompilerDAG.accepts l) p e := by
  rw [value_sound]
  change checked (CompilerDAG.primalAction l x) (·+·) (CompilerDAG.accepts l)
      (CompilerCSE.optimize (CompilerDAG.prepare budget ww sw d p)) e = _
  rw [CompilerCSE.optimize_checked _ _ _ (fun _ => rfl) (fun _ => rfl)]
  exact CompilerDAG.checked_prepare l budget ww sw d x p e

theorem mixed_replay_sound (p : Executable K Γ n) (l : CompilerScalar.Laws K) (x : Nat → Jet K) (e : Env (Jet K) Γ)
    (w : Vector (Jet K) n) (interval : Nat) : mixedReplay p l x e w interval = mixed p l x e w := by
  simp only [mixedReplay,mixed,CompilerReverse.replay_sound,CompilerReverse.mixed]

theorem mixed_projection (p : Executable K Γ n) (l : CompilerScalar.Laws K) (x : Nat → Jet K) (e : Env (Jet K) Γ) (w : Vector (Jet K) n) :
    (mixed p l x e w).map (CompilerReverse.projectResult Jet.value) =
      valueVjp p l (fun i => (x i).value) (e.map Jet.value) (vmap Jet.value w) := by
  rw [mixed,valueVjp,jet_sound,value_sound,← CompilerDAG.checked_jet_value]
  cases CompilerDAG.jetChecked l x p.program e <;> simp [CompilerReverse.mixed_primal]

#eval do
  let p := compile 2 1 1 (fun _ => 1) CompilerDAG.nonlinearFixture
  let l := CompilerScalar.rational
  let e : Env ℚ [2] := .cons #v[1,2] .nil
  let some r := valueVjp p l (fun i => i+2) e #v[1] | throw (IO.userError "checked VJP")
  unless r.output.toList == [130] && MixedPullback.atParam r.params 1 == 56 do
    throw (IO.userError "integrated VJP result")
  let bad : CompilerDAG.Source ℚ [1] 1 := .bind (.apply (.unary .inv 1) .here) (.output (.there .here))
  unless (value (compile 1 1 1 (fun _ => 0) bad) l (fun _ => 0) (.cons #v[0] .nil)).isNone do
    throw (IO.userError "scheduler skipped a failing dead guard")
  IO.println "PASS integrated nonlinear compiler and guard-aware schedule fixtures"

end AxiomADResearch.CompilerSchedule
