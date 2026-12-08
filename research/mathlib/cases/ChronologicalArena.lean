import TypedArenaContracts

namespace AxiomADResearch.ChronologicalArena

/-- Inclusive first/last events, one cell in a separate typed arena. -/
structure Cell where
  arena : Nat
  offset : Nat
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def key (a : Cell) : Nat × Nat := (a.arena,a.offset)
abbrev State := (Nat × Nat) → Option Nat

def fits (cap : Nat → Nat) (a : Cell) : Prop :=
  a.offset < cap a.arena ∧ a.first ≤ a.last

def allowed (s : State) (a : Cell) : Prop :=
  match s (key a) with
  | none => True
  | some e => e < a.first

instance (cap : Nat → Nat) (a : Cell) : Decidable (fits cap a) := by
  unfold fits; infer_instance
instance (s : State) (a : Cell) : Decidable (allowed s a) := by
  unfold allowed; split <;> infer_instance

def advance (s : State) (a : Cell) : State :=
  fun k => if k = key a then some a.last else s k

def check (cap : Nat → Nat) (s : State) : List Cell → Bool
  | [] => true
  | a :: xs => decide (fits cap a ∧ allowed s a) && check cap (advance s a) xs

def safe (a b : Cell) : Prop := key a ≠ key b ∨ a.last < b.first

def live (a : Cell) (t : Nat) : Prop := a.first ≤ t ∧ t ≤ a.last

instance (a : Cell) (t : Nat) : Decidable (live a t) := by
  unfold live; infer_instance

theorem check_cons (cap : Nat → Nat) (s : State) (a : Cell) (xs : List Cell) :
    check cap s (a :: xs) = true ↔ fits cap a ∧ allowed s a ∧ check cap (advance s a) xs = true := by
  simp [check, and_assoc]

theorem advance_key (s : State) (a : Cell) : advance s a (key a) = some a.last := by
  simp [advance]

theorem allowed_bound (s : State) (a : Cell) (e : Nat)
    (h : allowed s a) (he : s (key a) = some e) : e < a.first := by
  simpa [allowed,he] using h

/-- Replacing an admitted expiration cannot move it backwards. -/
theorem advance_monotone (cap : Nat → Nat) (s : State) (a : Cell)
    (hf : fits cap a) (ha : allowed s a) (k : Nat × Nat) (e : Nat)
    (h : s k = some e) : ∃ e', advance s a k = some e' ∧ e ≤ e' := by
  by_cases hk : k = key a
  · subst k
    refine ⟨a.last, advance_key s a, ?_⟩
    have he := allowed_bound s a e ha h
    exact Nat.le_trans (Nat.le_of_lt he) hf.2
  · exact ⟨e,by simp [advance,hk,h],Nat.le_refl e⟩

/-- Any later admitted use of a slot starts after the expiration in the
    initial state, even if intermediate allocations overwrite that state. -/
theorem check_previous (cap : Nat → Nat) (s : State) (xs : List Cell)
    (h : check cap s xs = true) (b : Cell) (hb : b ∈ xs) (e : Nat)
    (he : s (key b) = some e) : e < b.first := by
  induction xs generalizing s e with
  | nil => simp at hb
  | cons a xs ih =>
    obtain ⟨hf,ha,hr⟩ := (check_cons cap s a xs).mp h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact allowed_bound s b e ha he
    · obtain ⟨e',he',hle⟩ := advance_monotone cap s a hf ha (key b) e he
      exact Nat.lt_of_le_of_lt hle (ih (advance s a) hr hb e' he')

theorem check_fits (cap : Nat → Nat) (s : State) (xs : List Cell)
    (h : check cap s xs = true) (b : Cell) (hb : b ∈ xs) : fits cap b := by
  induction xs generalizing s with
  | nil => simp at hb
  | cons a xs ih =>
    obtain ⟨hf,_,hr⟩ := (check_cons cap s a xs).mp h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hf
    · exact ih (advance s a) hr hb

/-- Linear last-expiration admission implies the global pairwise safety
    property; the proof does not depend on the allocator's choice of slots. -/
theorem check_pairwise (cap : Nat → Nat) (s : State) (xs : List Cell)
    (h : check cap s xs = true) : xs.Pairwise safe := by
  induction xs generalizing s with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    obtain ⟨_,_,hr⟩ := (check_cons cap s a xs).mp h
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (advance s a) hr⟩
    intro b hb
    by_cases hk : key a = key b
    · apply Or.inr
      apply check_previous cap (advance s a) xs hr b hb a.last
      rw [← hk,advance_key]
    · exact Or.inl hk

theorem safe_live (a b : Cell) (h : safe a b) (t : Nat)
    (ha : live a t) (hb : live b t) : key a ≠ key b := by
  rcases h with h | h
  · exact h
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hb.1 ha.2) h)

theorem admitted_no_alias (cap : Nat → Nat) (xs : List Cell)
    (h : check cap (fun _ => none) xs = true) (i j : Fin xs.length)
    (hij : i.val < j.val) (t : Nat) (hi : live (xs.get i) t)
    (hj : live (xs.get j) t) : key (xs.get i) ≠ key (xs.get j) := by
  exact safe_live _ _ (List.Pairwise.rel_getElem_of_lt i.isLt j.isLt
    (check_pairwise cap _ xs h) hij) t hi hj

/-- A write to a physical cell leaves every other live logical register
    unchanged. This is the local simulation invariant for an arena executor. -/
def write {α : Type} (m : (Nat × Nat) → α) (a : Cell) (v : α) : (Nat × Nat) → α :=
  fun k => if k = key a then v else m k

theorem write_same {α : Type} (m : (Nat × Nat) → α) (a : Cell) (v : α) :
    write m a v (key a) = v := by simp [write]

theorem write_other_live {α : Type} (m : (Nat × Nat) → α) (a b : Cell) (v : α)
    (t : Nat) (h : safe a b ∨ safe b a) (ha : live a t) (hb : live b t) :
    write m a v (key b) = m (key b) := by
  have hn : key b ≠ key a := h.elim
    (fun h => Ne.symm (safe_live a b h t ha hb)) (fun h => safe_live b a h t hb ha)
  simp [write,hn]

/-- The physical arena represents exactly the values of the live logical
    registers. Dead registers may have been overwritten. -/
def Represents {α : Type} (xs : List Cell) (t : Nat)
    (logical : Fin xs.length → α) (physical : (Nat × Nat) → α) : Prop :=
  ∀ r, live (xs.get r) t → physical (key (xs.get r)) = logical r

def writeLogical {α : Type} {n : Nat} (m : Fin n → α) (r : Fin n) (v : α) : Fin n → α :=
  fun i => if i = r then v else m i

/-- At each event only the new destination may become live. Every other
    live register must already have been live at the previous event.
    Together with admitted layout nonaliasing this proves preservation of
    the logical register values under reuse, not merely address safety. -/
theorem represents_step {α : Type} (cap : Nat → Nat) (xs : List Cell)
    (h : check cap (fun _ => none) xs = true) (t u : Nat)
    (logical : Fin xs.length → α) (physical : (Nat × Nat) → α)
    (hr : Represents xs t logical physical) (dst : Fin xs.length) (v : α)
    (hd : live (xs.get dst) u)
    (persist : ∀ i, i ≠ dst → live (xs.get i) u → live (xs.get i) t) :
    Represents xs u (writeLogical logical dst v) (write physical (xs.get dst) v) := by
  intro i hi
  by_cases he : i = dst
  · subst i
    simp [writeLogical,write]
  · have hn : key (xs.get i) ≠ key (xs.get dst) := by
      have hne : i.val ≠ dst.val := fun e => he (Fin.ext e)
      have hh : i.val < dst.val ∨ dst.val < i.val := by omega
      rcases hh with hlt | hgt
      · exact admitted_no_alias cap xs h i dst hlt u hi hd
      · exact Ne.symm (admitted_no_alias cap xs h dst i hgt u hd hi)
    unfold writeLogical write
    rw [ite_eq_right hn, ite_eq_right he]
    exact hr i (persist i he hi)

structure Event (α : Type) (n : Nat) where
  time : Nat
  dst : Fin n
  value : α

def validEvents {α : Type} (xs : List Cell) (t : Nat) : List (Event α xs.length) → Prop
  | [] => True
  | e :: es => t ≤ e.time ∧ live (xs.get e.dst) e.time ∧
      (∀ i, i ≠ e.dst → live (xs.get i) e.time → live (xs.get i) t) ∧
      validEvents xs e.time es

def finalTime {α : Type} {n : Nat} (t : Nat) : List (Event α n) → Nat
  | [] => t
  | e :: es => finalTime e.time es

def runPhysical {α : Type} (xs : List Cell) (m : (Nat × Nat) → α) :
    List (Event α xs.length) → (Nat × Nat) → α
  | [] => m
  | e :: es => runPhysical xs (write m (xs.get e.dst) e.value) es

def runLogical {α : Type} {n : Nat} (m : Fin n → α) : List (Event α n) → Fin n → α
  | [] => m
  | e :: es => runLogical (writeLogical m e.dst e.value) es

/-- Whole sequence of admitted writes preserves live values. Event values
    are supplied by the logical evaluator; this theorem does not verify
    native computation of the event values or extraction of the schedule. -/
theorem represents_run {α : Type} (cap : Nat → Nat) (xs : List Cell)
    (h : check cap (fun _ => none) xs = true) (t : Nat)
    (logical : Fin xs.length → α) (physical : (Nat × Nat) → α)
    (hr : Represents xs t logical physical) (es : List (Event α xs.length))
    (he : validEvents xs t es) :
    Represents xs (finalTime t es) (runLogical logical es) (runPhysical xs physical es) := by
  induction es generalizing t logical physical with
  | nil => exact hr
  | cons e es ih =>
    rcases he with ⟨_,hd,hp,ht⟩
    exact ih e.time _ _ (represents_step cap xs h t e.time logical physical hr e.dst e.value hd hp) ht

example : check (fun _ => 1) (fun _ => none) [⟨0,0,0,3⟩,⟨0,0,4,8⟩] = true := by decide
example : check (fun _ => 1) (fun _ => none) [⟨0,0,0,3⟩,⟨0,0,3,8⟩] = false := by decide
example : check (fun _ => 1) (fun _ => none) [⟨0,0,0,3⟩,⟨1,0,1,8⟩] = true := by decide
example : check (fun _ => 1) (fun _ => none) [⟨0,1,0,3⟩] = false := by decide

end AxiomADResearch.ChronologicalArena
