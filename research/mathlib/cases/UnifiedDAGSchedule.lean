import UnifiedOperatorDAG

namespace AxiomADResearch.UnifiedSchedule

open UnifiedDAG
open OperatorJet (Jet jetAdd)
variable {M : Nat → Nat → Type}

/-- The shape of a dead slot is retained, but its vector value is removed.
No register renumbering or unchecked cast is required. -/
inductive Slots (α : Type) : List Nat → Type where
  | nil : Slots α []
  | cons {n Γ} (value : Option (Vector α n)) (rest : Slots α Γ) : Slots α (n::Γ)

def Slots.get : Slots α Γ → Ref Γ n → Option (Vector α n)
  | .cons v _, .here => v
  | .cons _ e, .there r => e.get r

def Slots.ofEnv : Env α Γ → Slots α Γ
  | .nil => .nil
  | .cons v e => .cons (some v) (ofEnv e)

@[simp] theorem slots_of_env (e : Env α Γ) (r : Ref Γ n) : (Slots.ofEnv e).get r = some (e.get r) := by
  induction r with
  | here => cases e; rfl
  | there r ih => cases e; exact ih _

def Slots.trim : Slots α Γ → (Nat → Bool) → Slots α Γ
  | .nil, _ => .nil
  | .cons v e, keep => .cons (if keep 0 then v else none) (e.trim (fun k => keep (k+1)))

theorem trim_get (e : Slots α Γ) (keep : Nat → Bool) (r : Ref Γ n) :
    (e.trim keep).get r = if keep r.depth then e.get r else none := by
  induction r generalizing keep with
  | here => cases e; rfl
  | there r ih => cases e; exact ih _ _

def reads : Instr M Γ n → List Nat
  | .apply _ r => [r.depth]
  | .add r s => [r.depth,s.depth]

def oldKeys (after : List Nat) : List Nat :=
  after.filterMap fun k => match k with | 0 => none | j+1 => some j

private theorem mem_old (after : List Nat) (k : Nat) : k ∈ oldKeys after ↔ k+1 ∈ after := by
  induction after with
  | nil => simp [oldKeys]
  | cons a rest ih =>
    cases a with
    | zero => simp [oldKeys,← ih]
    | succ a => simp [oldKeys,← ih]

def before (i : Instr M Γ n) (after : List Nat) : List Nat :=
  oldKeys after ++ (if 0 ∈ after then reads i else [])

/-- Precompute liveness once during compilation, rather than recalculating it
at every model evaluation. A single-use result can be dropped immediately. -/
inductive Schedule (M : Nat → Nat → Type) : List Nat → Nat → Type where
  | output {Γ n} (r : Ref Γ n) : Schedule M Γ n
  | step {Γ m n} (i : Instr M Γ m) (after : List Nat) (next : Schedule M (m::Γ) n) : Schedule M Γ n

def annotate : Program M Γ n → List Nat × Schedule M Γ n
  | .output r => ([r.depth],.output r)
  | .bind i p =>
    let (keys,s) := annotate p
    (before i keys,.step i keys s)

def evalSlot (act : Action M α) (add : α → α → α) (e : Slots α Γ) : Instr M Γ n → Option (Vector α n)
  | .apply a r => (e.get r).map (act a)
  | .add r s => do
    let v ← e.get r
    let w ← e.get s
    pure (addVec add v w)

def Agree (live : List Nat) (s : Slots α Γ) (e : Env α Γ) : Prop :=
  ∀ {n} (r : Ref Γ n), r.depth ∈ live → s.get r = some (e.get r)

theorem eval_slot_sound (act : Action M α) (add : α → α → α) (s : Slots α Γ) (e : Env α Γ)
    (i : Instr M Γ n) (h : Agree (reads i) s e) : evalSlot act add s i = some (i.eval act add e) := by
  cases i with
  | apply a r => simp only [evalSlot,Instr.eval,h r (by simp [reads]),Option.map_some]
  | add r t =>
    simp only [evalSlot,Instr.eval,h r (by simp [reads]),h t (by simp [reads])]
    rfl

/-- In a pure, total exact-real/rational program a dead instruction may be
skipped. Effectful or exception-producing instructions require a different
contract and are deliberately absent from this IR. -/
def execute (act : Action M α) (add : α → α → α) : Schedule M Γ n → Slots α Γ → Option (Vector α n)
  | .output r, e => e.get r
  | .step i after p, e =>
    let v := if 0 ∈ after then evalSlot act add e i else none
    let rest := e.trim (fun k => decide (k+1 ∈ after))
    execute act add p (.cons v rest)

/-- The actual trimmed and dead-code-skipping execution preserves the output
of the untrimmed typed DAG for arbitrary pure actions and scalar addition. -/
theorem execute_sound (act : Action M α) (add : α → α → α) (p : Program M Γ n)
    (s : Slots α Γ) (e : Env α Γ) (h : Agree (annotate p).1 s e) :
    execute act add (annotate p).2 s = some (UnifiedDAG.execute act add p e) := by
  induction p with
  | output r => exact h r (by simp [annotate])
  | bind i p ih =>
    let after := (annotate p).1
    have hb : Agree (before i after) s e := h
    simp only [annotate,execute,UnifiedDAG.execute]
    apply ih
    intro k r hr
    cases r with
    | here =>
      have hz : 0 ∈ (annotate p).1 := hr
      simp only [Slots.get,Env.get,hz,ite_true]
      apply eval_slot_sound
      intro n r hread
      apply hb r
      exact List.mem_append_right _ (by simpa only [after,hz,ite_true] using hread)
    | there r =>
      have hm : r.depth + 1 ∈ (annotate p).1 := hr
      simp only [Slots.get,Env.get,trim_get,hm,decide_true,ite_true]
      apply hb r
      exact List.mem_append_left _ ((mem_old after r.depth).mpr hm)

/-- Full input environments are converted into slots only at the API boundary.
The prepared schedule contains no active vector cache across evaluations. -/
def run (act : Action M α) (add : α → α → α) (p : List Nat × Schedule M Γ n)
    (e : Env α Γ) : Option (Vector α n) :=
  execute act add p.2 ((Slots.ofEnv e).trim (fun k => decide (k ∈ p.1)))

theorem run_sound (act : Action M α) (add : α → α → α) (p : Program M Γ n) (e : Env α Γ) :
    run act add (annotate p) e = some (UnifiedDAG.execute act add p e) := by
  apply execute_sound
  intro n r hr
  simp [trim_get,hr]

def executedCount : Schedule M Γ n → Nat
  | .output _ => 0
  | .step _ after p => (if 0 ∈ after then 1 else 0) + executedCount p

theorem executed_count_le (p : Program M Γ n) : executedCount (annotate p).2 ≤ instructions p := by
  induction p with
  | output r => simp [annotate,executedCount,instructions]
  | bind i p ih => simp only [annotate,executedCount,instructions]; split <;> omega

variable {K : Type} [Field K]
abbrev PreparedSchedule (K : Type) (Γ : List Nat) (n : Nat) := List Nat × Schedule (MixedOperator.Plan K) Γ n

def prepare [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (p : Source K Γ n) : PreparedSchedule K Γ n :=
  annotate (UnifiedDAG.prepare budget ww sw d p)

def runPrimal (p : PreparedSchedule K Γ n) (x : Nat → K) (e : Env K Γ) : Option (Vector K n) :=
  run (fun a v => MixedOperator.run a x v) (·+·) p e

def runJet (p : PreparedSchedule K Γ n) (x : Nat → Jet K) (e : Env (Jet K) Γ) : Option (Vector (Jet K) n) :=
  run (fun a v => MixedOperator.runJet a x v) jetAdd p e

theorem compile_primal [DecidableEq K] (budget ww sw : Nat) (d x : Nat → K)
    (p : Source K Γ n) (e : Env K Γ) :
    runPrimal (prepare budget ww sw d p) x e = some (reference d x p e) := by
  rw [runPrimal,prepare,run_sound]
  exact congrArg some (UnifiedDAG.prepare_sound budget ww sw d x p e)

theorem compile_jet [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (x : Nat → Jet K)
    (p : Source K Γ n) (e : Env (Jet K) Γ) :
    runJet (prepare budget ww sw d p) x e = some (referenceJet d x p e) := by
  rw [runJet,prepare,run_sound]
  exact congrArg some (UnifiedDAG.prepare_jet_sound budget ww sw d x p e)

/-- Dead rectangular operation, repeated read, and a live old input. -/
def deadFixture : Source ℚ [2] 2 :=
  let a : Fin 3 → Fin 2 → Staging.Coeff ℚ := fun _ _ => .active 0
  .bind (.apply a .here) (.bind (.add (.there .here) (.there .here)) (.output .here))

#eval do
  let d : Nat → ℚ := fun i => i+1
  let c := prepare 2 1 1 d deadFixture
  unless executedCount c.2 == 1 do throw (IO.userError "dead instruction not eliminated")
  let v : Vector ℚ 2 := Vector.ofFn fun i => i.val+1
  let e := Env.cons v Env.nil
  let some z := runPrimal c (fun _ => 7) e | throw (IO.userError "lost live value")
  unless z.toList == [2,4] do throw (IO.userError "repeated register read")
  let c := prepare 2 1 1 d sharedFixture
  let v : Vector (Jet ℚ) 2 := Vector.ofFn fun i => ⟨i.val+1,2,1⟩
  let e := Env.cons v Env.nil
  let x : Nat → Jet ℚ := fun i => ⟨i+1,1,2⟩
  let some z := runJet c x e | throw (IO.userError "lost live jet")
  let q := referenceJet d x sharedFixture e
  unless (List.finRange 3).all (fun i => (z.get i).value == (q.get i).value &&
    (z.get i).first == (q.get i).first && (z.get i).second == (q.get i).second) do
    throw (IO.userError "scheduled jet mismatch")
  IO.println "PASS unified liveness schedule fixtures"

end AxiomADResearch.UnifiedSchedule
