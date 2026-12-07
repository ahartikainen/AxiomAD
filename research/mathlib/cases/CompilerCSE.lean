import CompilerNonlinearDAG

namespace AxiomADResearch.CompilerCSE

open UnifiedDAG
open CompilerDAG (Kernel Guard instrGuard checked)
open OperatorJet (Jet jetAdd vmap)

/-- The same decoder is used by the portable loader. A dynamic register
address can only produce a reference of the actual stored shape. -/
def refAt : (Γ : List Nat) → Nat → Option (Sigma (Ref Γ))
  | [],_ => none
  | n::_,0 => some ⟨n,.here⟩
  | _::Γ,k+1 => (refAt Γ k).map fun a => ⟨a.1,.there a.2⟩

theorem ref_at_depth (r : Ref Γ n) : refAt Γ r.depth = some ⟨n,r⟩ := by
  induction r with
  | here => rfl
  | there r ih => simp [Ref.depth,refAt,ih]

theorem same_depth (r : Ref Γ n) (s : Ref Γ m) (h : r.depth = s.depth) :
    (⟨n,r⟩ : Sigma (Ref Γ)) = ⟨m,s⟩ := by
  have hr := ref_at_depth r
  rw [h,ref_at_depth s] at hr
  exact (Option.some.inj hr).symm

theorem ref_injective (r s : Ref Γ n) (h : r.depth = s.depth) : r = s := by
  have he := same_depth r s h
  exact eq_of_heq (Sigma.mk.inj he).2

/-- Only syntactically identical pure primitive instructions are interned.
Opaque matrix closures are NOT compared using sampled matrix entries. -/
inductive Key where
  | unary (u : CompilerScalar.Unary) (a : Nat)
  | sum (a : Nat)
  | add (a b : Nat)
  deriving DecidableEq, Repr

variable {M : Nat → Nat → Type}

def key : Instr (Kernel M) Γ n → Option Key
  | .apply a r => match a with
    | .unary u _ => some (.unary u r.depth)
    | .sum _ => some (.sum r.depth)
    | _ => none
  | .add r s => some (.add r.depth s.depth)

theorem key_sound (i j : Instr (Kernel M) Γ n) (k : Key)
    (hi : key i = some k) (hj : key j = some k) : i = j := by
  have h := hi.trans hj.symm
  cases i with
  | add r s =>
    cases j with
    | add t u =>
      simp only [key,Option.some.injEq,Key.add.injEq] at h
      rw [ref_injective r t h.1,ref_injective s u h.2]
    | apply a r' => cases a <;> simp [key] at h
  | apply a r =>
    cases a with
    | matrix a => simp [key] at hi
    | copy n => simp [key] at hi
    | unary u n =>
      cases j with
      | add r' s' => simp [key] at h
      | apply a' r' =>
        cases a' with
        | matrix a' => simp [key] at h
        | copy n => simp [key] at h
        | sum m => simp [key] at h
        | unary v n =>
          simp only [key,Option.some.injEq,Key.unary.injEq] at h
          rw [h.1,ref_injective r r' h.2]
    | sum m =>
      cases j with
      | add r' s' => simp [key] at h
      | apply a' r' =>
        cases a' with
        | matrix a' => simp [key] at h
        | copy n => simp [key] at h
        | unary v n => simp [key] at h
        | sum k =>
          simp only [key,Option.some.injEq,Key.sum.injEq] at h
          have he := same_depth r r' h
          have hh := congrArg Sigma.fst he
          dsimp only at hh
          cases hh
          rw [ref_injective r r' h]

structure Entry (M : Nat → Nat → Type) (Γ : List Nat) where
  size : Nat
  instr : Instr (Kernel M) Γ size
  ref : Ref Γ size

def weaken : Instr (Kernel M) Γ n → Instr (Kernel M) (m::Γ) n
  | .apply a r => .apply a (.there r)
  | .add r s => .add (.there r) (.there s)

def Entry.lift (m : Nat) (a : Entry M Γ) : Entry M (m::Γ) :=
  ⟨a.size,weaken a.instr,.there a.ref⟩

def extend (memo : List (Entry M Γ)) (i : Instr (Kernel M) Γ n) : List (Entry M (n::Γ)) :=
  ⟨n,weaken i,.here⟩ :: memo.map (Entry.lift n)

def find (k : Key) (n : Nat) : List (Entry M Γ) → Option (Ref Γ n)
  | [] => none
  | a::rest =>
    if h : a.size = n then
      if key a.instr = some k then some (h ▸ a.ref) else find k n rest
    else find k n rest

def lookup (memo : List (Entry M Γ)) (i : Instr (Kernel M) Γ n) : Option (Ref Γ n) :=
  (key i).bind fun k => find k n memo

def choose (memo : List (Entry M Γ)) (i : Instr (Kernel M) Γ n) : Instr (Kernel M) Γ n :=
  match lookup memo i with
  | some r => .apply (.copy n) r
  | none => i

/-- Memo validity also records successful guards. Replacing a duplicate
partial operation by its prior value cannot erase a failing domain check. -/
def MemoValid (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (e : Env α Γ) (memo : List (Entry M Γ)) : Prop :=
  ∀ a ∈ memo, a.instr.eval act add e = e.get a.ref ∧ instrGuard g e a.instr = true

theorem find_sound (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (e : Env α Γ) (memo : List (Entry M Γ)) (hm : MemoValid act add g e memo)
    (i : Instr (Kernel M) Γ n) (k : Key) (hk : key i = some k) (r : Ref Γ n)
    (hr : find k n memo = some r) : i.eval act add e = e.get r ∧ instrGuard g e i = true := by
  induction memo with
  | nil => simp [find] at hr
  | cons a rest ih =>
    have ht : MemoValid act add g e rest := fun b hb => hm b (by simp [hb])
    rcases a with ⟨size,j,s⟩
    by_cases h : size = n
    · subst size
      by_cases hj : key j = some k
      · have he := key_sound i j k hk hj
        subst j
        have hs : s = r := by simpa [find,hj] using hr
        subst r
        exact hm ⟨n,i,s⟩ (by simp)
      · apply ih ht
        simpa [find,hj] using hr
    · apply ih ht
      simpa [find,h] using hr

theorem lookup_sound (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (e : Env α Γ) (memo : List (Entry M Γ)) (hm : MemoValid act add g e memo)
    (i : Instr (Kernel M) Γ n) (r : Ref Γ n) (hr : lookup memo i = some r) :
    i.eval act add e = e.get r ∧ instrGuard g e i = true := by
  cases hk : key i with
  | none => simp [lookup,hk] at hr
  | some k => exact find_sound act add g e memo hm i k hk r (by simpa [lookup,hk] using hr)

theorem extend_sound (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (e : Env α Γ) (memo : List (Entry M Γ)) (hm : MemoValid act add g e memo)
    (i : Instr (Kernel M) Γ n) (hi : instrGuard g e i = true) :
    MemoValid act add g (.cons (i.eval act add e) e) (extend memo i) := by
  intro a ha
  simp only [extend,List.mem_cons,List.mem_map] at ha
  rcases ha with rfl | ⟨b,hb,rfl⟩
  · cases i <;> exact ⟨rfl,hi⟩
  · have hh := hm b hb
    rcases b with ⟨size,j,r⟩
    cases j <;> exact hh

/-- A global, exact-key common-subexpression pass. Reuse an existing
vector register via an identity alias; no source instruction is moved
before a prior domain check. All shape information is retained. -/
def pass (memo : List (Entry M Γ)) : Program (Kernel M) Γ n → Program (Kernel M) Γ n
  | .output r => .output r
  | .bind i p => .bind (choose memo i) (pass (extend memo i) p)

def optimize (p : Program (Kernel M) Γ n) : Program (Kernel M) Γ n := pass [] p

theorem choose_sound (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (hcopy : ∀ {n} (v : Vector α n), act (.copy n) v = v)
    (gcopy : ∀ {n} (v : Vector α n), g (.copy n) v = true)
    (e : Env α Γ) (memo : List (Entry M Γ)) (hm : MemoValid act add g e memo)
    (i : Instr (Kernel M) Γ n) :
    (choose memo i).eval act add e = i.eval act add e ∧
      instrGuard g e (choose memo i) = instrGuard g e i := by
  cases h : lookup memo i with
  | none => simp [choose,h]
  | some r =>
    have hs := lookup_sound act add g e memo hm i r h
    rw [choose,h]
    constructor
    · change act (.copy n) (e.get r) = i.eval act add e
      rw [hcopy,hs.1]
    · change g (.copy n) (e.get r) = instrGuard g e i
      rw [gcopy,hs.2]

theorem pass_checked (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (hcopy : ∀ {n} (v : Vector α n), act (.copy n) v = v)
    (gcopy : ∀ {n} (v : Vector α n), g (.copy n) v = true)
    (p : Program (Kernel M) Γ n) (e : Env α Γ) (memo : List (Entry M Γ))
    (hm : MemoValid act add g e memo) :
    checked act add g (pass memo p) e = checked act add g p e := by
  induction p with
  | output r => rfl
  | bind i p ih =>
    have h := choose_sound act add g hcopy gcopy e memo hm i
    simp only [pass,checked,h.1,h.2]
    cases hi : instrGuard g e i with
    | false => simp
    | true =>
      simp only [ite_true]
      exact ih _ _ (extend_sound act add g e memo hm i hi)

theorem optimize_checked (act : Action (Kernel M) α) (add : α → α → α) (g : Guard (Kernel M) α)
    (hcopy : ∀ {n} (v : Vector α n), act (.copy n) v = v)
    (gcopy : ∀ {n} (v : Vector α n), g (.copy n) v = true)
    (p : Program (Kernel M) Γ n) (e : Env α Γ) :
    checked act add g (optimize p) e = checked act add g p e :=
  pass_checked act add g hcopy gcopy p e [] (by simp [MemoValid])

theorem checked_total (act : Action (Kernel M) α) (add : α → α → α)
    (p : Program (Kernel M) Γ n) (e : Env α Γ) :
    checked act add (fun _ _ => true) p e = some (execute act add p e) := by
  induction p with
  | output r => rfl
  | bind i p ih => cases i <;> simp [checked,execute,instrGuard,ih]

theorem optimize_total (act : Action (Kernel M) α) (add : α → α → α)
    (hcopy : ∀ {n} (v : Vector α n), act (.copy n) v = v)
    (p : Program (Kernel M) Γ n) (e : Env α Γ) :
    execute act add (optimize p) e = execute act add p e := by
  have h := optimize_checked act add (fun _ _ => true) hcopy (fun _ => rfl) p e
  simpa only [checked_total,Option.some.injEq] using h

/-- Count actual non-alias instructions in the pure extended program. -/
def work : Program (Kernel M) Γ n → Nat
  | .output _ => 0
  | .bind (.apply (.copy _) _) p => work p
  | .bind _ p => 1 + work p

theorem pass_work (p : Program (Kernel M) Γ n) (memo : List (Entry M Γ)) : work (pass memo p) ≤ work p := by
  induction p with
  | output r => simp [pass,work]
  | bind i p ih =>
    have h := ih (extend memo i)
    cases hl : lookup memo i with
    | some r =>
      simp only [pass,choose,hl,work]
      cases i with
      | add => simp only [work]; omega
      | apply a r => cases a <;> simp only [work] <;> omega
    | none =>
      simp only [pass,choose,hl]
      cases i with
      | add => simp only [work]; omega
      | apply a r => cases a <;> simp only [work] <;> omega

#eval do
  let p := CompilerDAG.prepare 2 1 1 (fun _ => 1) CompilerDAG.nonlinearFixture
  let q := optimize p
  unless work p == 5 && work q == 4 do throw (IO.userError "CSE did not reuse square")
  let x : Nat → Jet ℚ := fun i => ⟨i+2,1,0⟩
  let e := Env.cons (Vector.ofFn fun i : Fin 2 => (⟨i.val+1,0,0⟩ : Jet ℚ)) Env.nil
  let l := CompilerScalar.rational
  let some a := CompilerDAG.jetChecked l x p e | throw (IO.userError "CSE original jet")
  let some b := CompilerDAG.jetChecked l x q e | throw (IO.userError "CSE optimized jet")
  unless (a.get 0).value == (b.get 0).value && (a.get 0).first == (b.get 0).first && (a.get 0).second == (b.get 0).second do
    throw (IO.userError "CSE jet mismatch")
  -- Duplicate invalid reciprocal must not turn a rejected program valid.
  let bad : CompilerDAG.Source ℚ [1] 1 := .bind (.apply (.unary .inv 1) .here)
    (.bind (.apply (.unary .inv 1) (.there .here)) (.output .here))
  let q := optimize (CompilerDAG.prepare 1 1 1 (fun _ => 0) bad)
  unless (CompilerDAG.valueChecked l (fun _ => 0) q (.cons #v[0] .nil)).isNone do
    throw (IO.userError "CSE erased a failed guard")
  IO.println "PASS global exact-key CSE fixtures"

end AxiomADResearch.CompilerCSE
