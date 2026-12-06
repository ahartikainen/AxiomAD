import SharedOperatorMemo

namespace AxiomADResearch.Lifetime

/-- Register instructions with explicit read sets. The supplied operators are
pure and can be the compiled homogeneous vector kernels. -/
inductive Op where
  | input (i : Nat)
  | apply (op arg : Nat)
  | combine (a b : Nat)
  deriving Repr, DecidableEq, BEq

structure Instr where
  target : Nat
  op : Op
  deriving Repr, DecidableEq, BEq

abbrev Env (α : Type) := List (Nat × α)

def read {α : Type} (e : Env α) (k : Nat) : Option α :=
  (e.find? (fun p => p.1 == k)).map Prod.snd

def erase {α : Type} (e : Env α) (k : Nat) : Env α := e.filter fun p => p.1 != k

def write {α : Type} (e : Env α) (k : Nat) (v : Option α) : Env α :=
  match v with
  | none => erase e k
  | some x => (k,x)::erase e k

private theorem read_filter {α : Type} (e : Env α) (keep : Nat → Bool) (k : Nat) :
    read (e.filter (fun p => keep p.1)) k = if keep k then read e k else none := by
  induction e with
  | nil => by_cases h : keep k <;> simp [read,h]
  | cons p rest ih =>
    rcases p with ⟨j,v⟩
    by_cases h : j = k
    · subst j
      cases hk : keep k <;> simp [read,hk] at ih ⊢
      exact ih
    · cases hj : keep j <;> cases hk : keep k <;> simp [hj,hk,read,h] at ih ⊢ <;> exact ih

private theorem read_erase {α : Type} (e : Env α) (k j : Nat) :
    read (erase e k) j = if j = k then none else read e j := by
  unfold erase
  rw [read_filter e (fun x => x != k) j]
  by_cases h : j = k <;> simp [h]

theorem read_write {α : Type} (e : Env α) (k j : Nat) (v : Option α) :
    read (write e k v) j = if j = k then v else read e j := by
  cases v with
  | none => exact read_erase e k j
  | some x =>
    by_cases h : j = k
    · subst j; simp [write,read]
    · have h' : (k == j) = false := by simp [Ne.symm h]
      have hr : read ((k,x)::erase e k) j = read (erase e k) j := by
        unfold read
        rw [List.find?_cons]
        simp only [h']
      change read ((k,x)::erase e k) j = _
      rw [hr,read_erase]
      simp [h]

def Op.reads : Op → List Nat
  | .input _ => []
  | .apply _ arg => [arg]
  | .combine a b => [a,b]

def Op.eval {α : Type} (ctx : SharedMemo.Context α) (env : Env α) : Op → Option α
  | .input i => some (ctx.input i)
  | .apply op arg => (read env arg).map (ctx.apply op)
  | .combine a b => do
    let x ← read env a
    let y ← read env b
    some (ctx.combine x y)

def step {α : Type} (ctx : SharedMemo.Context α) (env : Env α) (i : Instr) : Env α :=
  write env i.target (i.op.eval ctx env)

def Agree {α : Type} (live : List Nat) (a b : Env α) : Prop :=
  ∀ k ∈ live, read a k = read b k

private theorem eval_agree {α : Type} (ctx : SharedMemo.Context α) (a b : Env α) (o : Op)
    (h : Agree o.reads a b) : o.eval ctx a = o.eval ctx b := by
  cases o with
  | input i => rfl
  | apply op arg => simp only [Op.eval]; rw [h arg (by simp [Op.reads])]
  | combine i j => simp only [Op.eval]; rw [h i (by simp [Op.reads]), h j (by simp [Op.reads])]

/-- Backward liveness, including requested outputs. A target overwritten by
this instruction need not remain live before it unless it is also read.
Duplicate keys do not affect correctness. -/
def before (i : Instr) (after : List Nat) : List Nat :=
  i.op.reads ++ after.filter (· != i.target)

def liveBefore : List Instr → List Nat → List Nat
  | [], outputs => outputs
  | i::rest, outputs => before i (liveBefore rest outputs)

/-- Materialize a schedule with the exact conservative live-key list after
each instruction. This analysis runs independently of the values. -/
def schedule : List Instr → List Nat → List (Instr × List Nat)
  | [], _ => []
  | i::rest, outputs => (i,liveBefore rest outputs)::schedule rest outputs

def trim {α : Type} (env : Env α) (live : List Nat) : Env α :=
  env.filter (fun p => live.contains p.1)

theorem trim_live {α : Type} (env : Env α) (live : List Nat) (k : Nat) (h : k ∈ live) :
    read (trim env live) k = read env k := by
  unfold trim
  rw [read_filter]
  simp [h]

theorem trim_dead {α : Type} (env : Env α) (live : List Nat) (k : Nat) (h : k ∉ live) :
    read (trim env live) k = none := by
  unfold trim
  rw [read_filter]
  simp [h]

theorem step_agree {α : Type} (ctx : SharedMemo.Context α) (i : Instr) (after : List Nat)
    (a b : Env α) (h : Agree (before i after) a b) : Agree after (step ctx a i) (step ctx b i) := by
  have he : i.op.eval ctx a = i.op.eval ctx b := by
    apply eval_agree
    intro j hj
    exact h j (List.mem_append_left _ hj)
  intro j hj
  unfold step
  rw [read_write,read_write,he]
  by_cases ht : j = i.target
  · simp [ht]
  · simp only [ht,ite_false]
    apply h
    apply List.mem_append_right
    simp [hj,ht]

def execute {α : Type} (ctx : SharedMemo.Context α) : List Instr → Env α → Env α
  | [], e => e
  | i::rest, e => execute ctx rest (step ctx e i)

def executeTrim {α : Type} (ctx : SharedMemo.Context α) : List (Instr × List Nat) → Env α → Env α
  | [], e => e
  | (i,live)::rest, e => executeTrim ctx rest (trim (step ctx e i) live)

/-- The actual trimmed runtime has the same observations as the untrimmed
runtime. Reassignments, repeated inputs, missing inputs and empty programs
are covered without an assumption of SSA. -/
theorem execute_sound {α : Type} (ctx : SharedMemo.Context α) (p : List Instr) (outputs : List Nat)
    (a b : Env α) (h : Agree (liveBefore p outputs) a b) :
    Agree outputs (executeTrim ctx (schedule p outputs) a) (execute ctx p b) := by
  induction p generalizing a b with
  | nil => exact h
  | cons i rest ih =>
    simp only [schedule,executeTrim,execute]
    apply ih
    have hs := step_agree ctx i (liveBefore rest outputs) a b h
    intro k hk
    rw [trim_live _ _ _ hk]
    exact hs k hk

/-- A program may also discard dead initial inputs before it executes. -/
def run {α : Type} (ctx : SharedMemo.Context α) (p : List Instr) (outputs : List Nat) (e : Env α) : List (Option α) :=
  let result := executeTrim ctx (schedule p outputs) (trim e (liveBefore p outputs))
  outputs.map (read result)

theorem run_sound {α : Type} (ctx : SharedMemo.Context α) (p : List Instr) (outputs : List Nat) (e : Env α) :
    run ctx p outputs e = outputs.map (read (execute ctx p e)) := by
  apply List.map_congr_left
  intro k hk
  exact execute_sound ctx p outputs _ _ (fun j hj => trim_live e _ j hj) k hk

/-- Every stored key after a trim really is live; dead values are physically
removed from the association list, not just marked inaccessible. -/
theorem retained_keys {α : Type} (e : Env α) (live : List Nat) (p : Nat × α)
    (h : p ∈ trim e live) : p.1 ∈ live := by
  have hp := (List.mem_filter.mp h).2
  exact List.contains_iff_mem.mp hp

#eval do
  let ctx : SharedMemo.Context Nat := ⟨fun i => i+1, fun _ v => 2*v, (·+·)⟩
  let p : List Instr := [⟨0,.input 2⟩,⟨1,.apply 0 0⟩,⟨2,.combine 1 1⟩,⟨1,.input 3⟩,⟨3,.combine 2 1⟩]
  let outputs := [3,3]
  unless run ctx p outputs [] == [some 16,some 16] do throw (IO.userError "trimmed execution")
  let final := executeTrim ctx (schedule p outputs) []
  unless final.length == 1 && read final 0 == none && read final 3 == some 16 do
    throw (IO.userError "dead registers not reclaimed")
  let q : List Instr := [⟨0,.apply 0 0⟩]
  unless run ctx q [0] [(0,3)] == [some 6] do throw (IO.userError "self overwrite")
  unless run ctx q [0] [] == [none] do throw (IO.userError "missing input")
  IO.println "PASS verified liveness and cache reclamation fixtures"

end AxiomADResearch.Lifetime
