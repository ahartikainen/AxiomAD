import Mathlib.Data.Finset.Basic

namespace AxiomADResearch.StructuredReplay

abbrev Env (α : Type) := Nat → Option α

/-- Each instruction is a deterministic checked function of its declared reads.
`none` is a guard failure. Reads of dead results are still required for guards. -/
structure Instruction (α : Type) where
  dst : Nat
  reads : List Nat
  eval : List (Option α) → Option α

def Agree {α : Type} (a b : Env α) (live : List Nat) : Prop :=
  ∀ r ∈ live, a r = b r

def mask {α : Type} (a : Env α) (live : List Nat) : Env α :=
  fun r => if r ∈ live then a r else none

def write {α : Type} (a : Env α) (r : Nat) (v : α) : Env α :=
  fun q => if q = r then some v else a q

def step {α : Type} (i : Instruction α) (a : Env α) : Option (Env α) :=
  (i.eval (i.reads.map a)).map (write a i.dst)

def need {α : Type} (i : Instruction α) (future : List Nat) : List Nat :=
  i.reads ++ future.filter (· != i.dst)

def frontier {α : Type} : List (Instruction α) → List Nat → List Nat
  | [], future => future
  | i::is, future => need i (frontier is future)

def execute {α : Type} : List (Instruction α) → Env α → Option (Env α)
  | [], a => some a
  | i::is, a => (step i a).bind (execute is)

def SameResult {α : Type} (a b : Option (Env α)) (live : List Nat) : Prop :=
  match a,b with
  | none,none => True
  | some a,some b => Agree a b live
  | _,_ => False

theorem mask_agrees {α : Type} (a : Env α) (live : List Nat) : Agree a (mask a live) live := by
  intro r hr
  simp [mask,hr]

theorem read_agrees {α : Type} (a b : Env α) (reads : List Nat) (h : Agree a b reads) :
    reads.map a = reads.map b := by
  apply List.map_congr_left
  exact h

theorem step_agrees {α : Type} (i : Instruction α) (a b : Env α) (future : List Nat)
    (h : Agree a b (need i future)) : SameResult (step i a) (step i b) future := by
  have hr : i.reads.map a = i.reads.map b := read_agrees a b i.reads (by
    intro r rmem
    exact h r (List.mem_append_left _ rmem))
  simp only [step,hr]
  cases i.eval (i.reads.map b) with
  | none => trivial
  | some v =>
    change Agree (write a i.dst v) (write b i.dst v) future
    intro r hm
    by_cases he : r = i.dst
    · simp [write,he]
    · simp only [write,he,ite_false]
      apply h r
      apply List.mem_append_right
      simp [hm,he]

theorem execute_agrees {α : Type} (code : List (Instruction α)) (a b : Env α)
    (future : List Nat) (h : Agree a b (frontier code future)) :
    SameResult (execute code a) (execute code b) future := by
  induction code generalizing a b with
  | nil => exact h
  | cons i is ih =>
    have hs := step_agrees i a b (frontier is future) h
    simp only [execute]
    cases ha : step i a <;> cases hb : step i b
    · trivial
    · simp [ha,hb,SameResult] at hs
    · simp [ha,hb,SameResult] at hs
    · exact ih _ _ (by simpa [ha,hb,SameResult] using hs)

/-- Restoring just the backward-computed frontier preserves the block result
and guard failures. This is a semantic contract for the checkpoint schedule,
not a claim that the Rust implementation has been formally refined. -/
theorem replay_agrees {α : Type} (code : List (Instruction α)) (a : Env α) (future : List Nat) :
    SameResult (execute code a) (execute code (mask a (frontier code future))) future :=
  execute_agrees code a _ future (mask_agrees a _)

theorem replay_failure {α : Type} (code : List (Instruction α)) (a : Env α) (future : List Nat)
    (h : execute code a = none) : execute code (mask a (frontier code future)) = none := by
  have hr := replay_agrees code a future
  rw [h] at hr
  cases hb : execute code (mask a (frontier code future))
  · rfl
  · simp [hb,SameResult] at hr

theorem replay_success {α : Type} (code : List (Instruction α)) (a out : Env α) (future : List Nat)
    (h : execute code a = some out) :
    ∃ b, execute code (mask a (frontier code future)) = some b ∧ Agree out b future := by
  have hr := replay_agrees code a future
  rw [h] at hr
  cases hb : execute code (mask a (frontier code future)) with
  | none => simp [hb,SameResult] at hr
  | some b => exact ⟨b,rfl,by simpa [hb,SameResult] using hr⟩

end AxiomADResearch.StructuredReplay
