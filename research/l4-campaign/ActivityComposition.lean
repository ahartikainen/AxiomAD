import Std

namespace AxiomAD.L4Campaign.ActivityComposition
set_option autoImplicit false

abbrev WordPair := UInt64 × UInt64
abbrev Core (Op T : Type) := List WordPair → List Op → List WordPair → Option (List T × List T)
def limit : Nat := 1048576

def finite (w : UInt64) : Bool := w / 4503599627370496 % 2048 != 2047

def validPair (x : WordPair) : Bool := finite x.1 && finite x.2

def maskPair (x : WordPair) (a : Bool) : WordPair := (x.1, if a then x.2 else 0)

-- Match the staged wrapper's fail-closed admission, even for inactive words.
def admit {Op : Type} (x : List WordPair) (a : List Bool) (c : List Op)
    (s : List WordPair) : Prop :=
  x.length = a.length ∧ 0 < x.length + c.length ∧ x.length + c.length ≤ limit ∧
  s.length = x.length + c.length ∧ x.all validPair = true

instance {Op : Type} (x : List WordPair) (a : List Bool) (c : List Op)
    (s : List WordPair) : Decidable (admit x a c s) := by unfold admit; infer_instance

def maskLoop : List WordPair → List Bool → Option (List WordPair)
  | [], [] => some []
  | x::xs, a::as => if validPair x then (maskLoop xs as).map (fun r => maskPair x a :: r) else none
  | _, _ => none

-- All invalid pairs reject, even if the invalid direction is inactive.
theorem mask_loop_exact (xs : List WordPair) (as : List Bool) :
    maskLoop xs as = if xs.length = as.length ∧ xs.all validPair = true
      then some (List.zipWith maskPair xs as) else none := by
  induction xs generalizing as with
  | nil => cases as <;> simp [maskLoop]
  | cons x xs ih =>
    cases as with
    | nil => simp [maskLoop]
    | cons a as =>
      simp only [maskLoop, ih, List.length_cons, Nat.add_right_cancel_iff,
        List.all_cons, Bool.and_eq_true, List.zipWith_cons_cons]
      cases validPair x <;> simp

-- Projection is generic over the exact rounded value/adjoint pair type.
def project {T : Type} (zero : T) : List Bool → List T → List T
  | [], ys => ys
  | _::_, [] => []
  | a::as, y::ys => (if a then y else zero) :: project zero as ys

theorem project_length {T : Type} (z : T) (as : List Bool) (ys : List T) :
    (project z as ys).length = ys.length := by
  induction as generalizing ys with
  | nil => rfl
  | cons a as ih => cases ys <;> simp [project, ih]

theorem project_suffix {T : Type} (z : T) (as : List Bool) (ys : List T) :
    (project z as ys).drop as.length = ys.drop as.length := by
  induction as generalizing ys with
  | nil => rfl
  | cons a as ih => cases ys <;> simp [project, ih]

theorem project_index {T : Type} (z : T) (as : List Bool) (ys : List T) (i : Nat) :
    (project z as ys)[i]? = match as[i]? with
      | some false => ys[i]?.map (fun _ => z)
      | _ => ys[i]? := by
  induction as generalizing ys i with
  | nil => simp [project]
  | cons a as ih =>
    cases ys with
    | nil =>
      cases i with
      | zero => cases a <;> simp [project]
      | succ i => cases h : as[i]? with
        | none => simp [project,h]
        | some b => cases b <;> simp [project,h]
    | cons y ys => cases i <;> cases a <;> simp [project, ih]

theorem project_idempotent {T : Type} (z : T) (as : List Bool) (ys : List T) :
    project z as (project z as ys) = project z as ys := by
  induction as generalizing ys with
  | nil => rfl
  | cons a as ih => cases ys <;> cases a <;> simp [project, ih]

def projectChecked {T : Type} (z : T) (as : List Bool) (ys : List T) : Option (List T) :=
  if as.length ≤ ys.length ∧ ys.length ≤ limit then some (project z as ys) else none

-- Model the wrapper, using an arbitrary exact core and its result shape.
-- The core is an explicit function argument, not an axiom or a claim that
-- the actual Rust wrapper has been extracted.
def adapter {Op T : Type} (core : Core Op T) (z : T) (x : List WordPair)
    (a : List Bool) (c : List Op) (s : List WordPair) : Option (List T × List T) := do
  if x.length ≠ a.length ∨ x.length+c.length = 0 ∨ limit < x.length+c.length ∨
      s.length ≠ x.length+c.length then none else
    let masked ← maskLoop x a
    let (trace, adj) ← core masked c s
    let out ← projectChecked z a adj
    some (trace, out)

-- Independent expression: a single admission predicate, a zip mask, and
-- projection of the returned adjoint. No dependence on traversal tactics.
def adapterRef {Op T : Type} (core : Core Op T) (z : T) (x : List WordPair)
    (a : List Bool) (c : List Op) (s : List WordPair) : Option (List T × List T) :=
  if admit x a c s then
    (core (List.zipWith maskPair x a) c s).bind fun r =>
      (projectChecked z a r.2).map fun out => (r.1,out)
  else none

theorem adapter_exact {Op T : Type} (core : Core Op T) (z : T) (x : List WordPair)
    (a : List Bool) (c : List Op) (s : List WordPair) :
    adapter core z x a c s = adapterRef core z x a c s := by
  unfold adapter adapterRef
  rw [mask_loop_exact]
  split
  next h =>
    have hn : ¬ admit x a c s := by
      intro ha
      obtain ⟨hl,hp,hcap,hs,_⟩ := ha
      rcases h with h | h | h | h <;> omega
    rw [ite_eq_right hn]
  next h =>
    have hl : x.length = a.length := by omega
    have hp : 0 < x.length + c.length := by omega
    have hcap : x.length + c.length ≤ limit := by omega
    have hs : s.length = x.length + c.length := by omega
    by_cases hv : x.all validPair = true
    · have ha : admit x a c s := ⟨hl,hp,hcap,hs,hv⟩
      rw [ite_eq_left ⟨hl,hv⟩, ite_eq_left ha]
      change (core (List.zipWith maskPair x a) c s).bind (fun r => (projectChecked z a r.2).bind (fun out => some (r.1,out))) = _
      cases core (List.zipWith maskPair x a) c s with
      | none => rfl
      | some r =>
        rcases r with ⟨t,adj⟩
        change (projectChecked z a adj).bind (fun out => some (t,out)) = (projectChecked z a adj).map (fun out => (t,out))
        cases projectChecked z a adj <;> rfl
    · have hn : ¬ admit x a c s := fun ha => hv ha.2.2.2.2
      rw [ite_eq_right (fun ha => hv ha.2), ite_eq_right hn]
      rfl

-- The certified dense core promises full-length traces on success.
def coreShape {Op T : Type} (core : Core Op T) : Prop :=
  ∀ x c s t adj, core x c s = some (t,adj) →
    t.length = x.length+c.length ∧ adj.length = x.length+c.length

-- The outer adapter introduces no rejection after an admitted core succeeds.
theorem adapter_success {Op T : Type} (core : Core Op T) (z : T) (x : List WordPair)
    (a : List Bool) (c : List Op) (s : List WordPair) (t adj : List T)
    (shape : coreShape core) (ha : admit x a c s)
    (hc : core (List.zipWith maskPair x a) c s = some (t,adj)) :
    adapter core z x a c s = some (t, project z a adj) := by
  have hm : (List.zipWith maskPair x a).length = x.length := by simp [List.length_zipWith,ha.1]
  have h := (shape _ _ _ _ _ hc).2
  rw [hm] at h
  have hp : a.length ≤ adj.length ∧ adj.length ≤ limit := by
    obtain ⟨hl,_,hcap,_,_⟩ := ha
    omega
  rw [adapter_exact]
  simp [adapterRef,ha,hc,projectChecked,hp]

theorem adapter_rejection {Op T : Type} (core : Core Op T) (z : T) (x : List WordPair)
    (a : List Bool) (c : List Op) (s : List WordPair) (shape : coreShape core) :
    adapter core z x a c s = none ↔
      ¬ admit x a c s ∨ core (List.zipWith maskPair x a) c s = none := by
  by_cases ha : admit x a c s
  · cases h : core (List.zipWith maskPair x a) c s with
    | none => simp [adapter_exact,adapterRef,ha,h]
    | some r =>
      rcases r with ⟨t,adj⟩
      rw [adapter_success core z x a c s t adj shape ha h]
      simp [ha]
  · simp [adapter_exact,adapterRef,ha]

-- On admitted success the primal trace is exactly untouched, the full
-- adjoint extent is retained, and every intermediate adjoint is preserved.
theorem adapter_frame {Op T : Type} (core : Core Op T) (z : T) (x : List WordPair)
    (a : List Bool) (c : List Op) (s : List WordPair) (t adj : List T)
    (shape : coreShape core) (ha : admit x a c s)
    (hc : core (List.zipWith maskPair x a) c s = some (t,adj)) :
    ∃ out, adapter core z x a c s = some (t,out) ∧ out.length = adj.length ∧
      out.drop x.length = adj.drop x.length ∧
      ∀ (i : Nat), out[i]? = match a[i]? with
        | some false => adj[i]?.map (fun _ => z)
        | _ => adj[i]? := by
  refine ⟨project z a adj, adapter_success core z x a c s t adj shape ha hc,
    project_length z a adj, ?_, project_index z a adj⟩
  rw [ha.1]
  exact project_suffix z a adj

end AxiomAD.L4Campaign.ActivityComposition
