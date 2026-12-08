import NativeV4Consequences

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeV4ArenaTrace
open native_guards
open AxiomADResearch.NativeV4Admission
open AxiomADResearch.ChronologicalArena

/-- One machine-word cell in a typed or shaped arena. A shaped span is
    represented by its individual cells. The arena key is a logical identifier. -/
structure MachineCell where
  arena : Nat
  offset : Usize
  first : Usize
  last : Usize

def project (a : MachineCell) : Cell := ⟨a.arena,a.offset.val,a.first.val,a.last.val⟩

abbrev MachineState := (Nat × Nat) → Option Usize

def projectState (s : MachineState) : State := fun k => (s k).map (fun x : Usize => x.val)

def update (s : MachineState) (a : MachineCell) (endWord : Usize) : MachineState :=
  fun k => if k = key (project a) then some endWord else s k

/-- An accepted extracted cell update stores exactly the supplied new last
    event and discharges the model's strict expiration condition. -/
theorem cell_bridge (s : MachineState) (a : MachineCell) (endWord : Usize)
    (h : cell_advance (s (key (project a))) a.first a.last = ok (some endWord)) :
    endWord = a.last ∧ allowed (projectState s) (project a) := by
  rw [cell_advance_spec] at h
  cases hs : s (key (project a)) with
  | none =>
    simp [hs] at h
    exact ⟨h.symm, by simp [allowed,projectState,hs]⟩
  | some e =>
    by_cases he : e.val < a.first.val
    · simp [hs,he] at h
      exact ⟨h.symm, by
        unfold allowed projectState
        rw [hs]
        exact he⟩
    · simp [hs,he] at h

/-- The state update commutes with the exact natural-number projection. -/
theorem project_update (s : MachineState) (a : MachineCell) :
    projectState (update s a a.last) = advance (projectState s) (project a) := by
  funext k
  by_cases hk : k = key (project a)
  · simp [projectState,update,advance,hk,project]
  · simp [projectState,update,advance,hk]

/-- The real machine bounds and lifetime guards discharge `fits`. -/
theorem fits_bridge (cap : Nat → Usize) (a : MachineCell) (prev : Usize)
    (hb : prior_reference (cap a.arena) a.offset = ok true)
    (hl : lifetime_valid prev a.first a.last = ok true) :
    fits (fun k => (cap k).val) (project a) := by
  have h1 := prior_reference_spec (cap a.arena) a.offset
  rw [hb] at h1
  have h2 := lifetime_spec prev a.first a.last
  rw [hl] at h2
  exact ⟨of_decide_eq_true ((WP.spec_ok true).mp h1).symm,
    (of_decide_eq_true ((WP.spec_ok true).mp h2).symm).2⟩

/-- Explicit trace contract for the validator loop. Each record contains
    the successful results of the actual freshly extracted Rust guards.
    Connecting the entire Vec/slice loop to this trace remains separate. -/
inductive NativeTrace (cap : Nat → Usize) : MachineState → List MachineCell → Prop
  | nil (s : MachineState) : NativeTrace cap s []
  | cons {s : MachineState} {a : MachineCell} {xs : List MachineCell}
      (prev endWord : Usize)
      (bounds : prior_reference (cap a.arena) a.offset = ok true)
      (lifetime : lifetime_valid prev a.first a.last = ok true)
      (transition : cell_advance (s (key (project a))) a.first a.last = ok (some endWord))
      (rest : NativeTrace cap (update s a endWord) xs) : NativeTrace cap s (a :: xs)

/-- Composing any number of admitted extracted transitions discharges the
    existing chronological arena check; no numerical or alias premise is
    assumed beyond the explicit native transition trace. -/
theorem trace_sound (cap : Nat → Usize) (s : MachineState) (xs : List MachineCell)
    (h : NativeTrace cap s xs) :
    check (fun k => (cap k).val) (projectState s) (xs.map project) = true := by
  induction h with
  | nil => rfl
  | @cons s a xs prev endWord hb hl ht rest ih =>
    obtain ⟨he,ha⟩ := cell_bridge s a endWord ht
    subst endWord
    rw [project_update] at ih
    exact (check_cons _ _ _ _).mpr ⟨fits_bridge cap a prev hb hl,ha,ih⟩

/-- Global nonaliasing of every pair of projected cells, not just the
    most recently overwritten cell. -/
theorem trace_pairwise (cap : Nat → Usize) (s : MachineState) (xs : List MachineCell)
    (h : NativeTrace cap s xs) : (xs.map project).Pairwise safe :=
  check_pairwise _ _ _ (trace_sound cap s xs h)

/-- Two simultaneously live distinct positions in a trace from empty
    state have different physical keys. -/
theorem trace_no_alias (cap : Nat → Usize) (xs : List MachineCell)
    (h : NativeTrace cap (fun _ => none) xs) (i j : Fin (xs.map project).length)
    (hij : i.val < j.val) (t : Nat)
    (hi : live ((xs.map project).get i) t) (hj : live ((xs.map project).get j) t) :
    key ((xs.map project).get i) ≠ key ((xs.map project).get j) := by
  apply admitted_no_alias (fun k => (cap k).val) _ _ i j hij t hi hj
  exact trace_sound cap (fun _ => none) xs h

/-- The existing whole-run logical/physical simulation is now available
    for a trace of admitted extracted guards. It still assumes that the
    executor emits the specified writes and events, not native AD values. -/
theorem trace_represents_run {α : Type} (cap : Nat → Usize) (xs : List MachineCell)
    (h : NativeTrace cap (fun _ => none) xs) (t : Nat)
    (logical : Fin (xs.map project).length → α) (physical : (Nat × Nat) → α)
    (hr : Represents (xs.map project) t logical physical)
    (es : List (Event α (xs.map project).length))
    (he : validEvents (xs.map project) t es) :
    Represents (xs.map project) (finalTime t es) (runLogical logical es)
      (runPhysical (xs.map project) physical es) := by
  apply represents_run (fun k => (cap k).val) _ _ t logical physical hr es he
  exact trace_sound cap (fun _ => none) xs h

end AxiomADResearch.NativeV4ArenaTrace
