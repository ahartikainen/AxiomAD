import FixedOperatorCompiler

namespace AxiomADResearch.SharedMemo

/-- Homogeneous vector DAG language: indexed inputs, indexed fixed operators
and an ordered binary combination. Equal syntax identifies a common node.
The environment and operator table must stay fixed for a cache lifetime. -/
inductive Expr where
  | input (i : Nat)
  | apply (op : Nat) (x : Expr)
  | combine (a b : Expr)
  deriving Repr, DecidableEq, BEq

structure Context (α : Type) where
  input : Nat → α
  apply : Nat → α → α
  combine : α → α → α

def eval {α : Type} (ctx : Context α) : Expr → α
  | .input i => ctx.input i
  | .apply op e => ctx.apply op (eval ctx e)
  | .combine a b => ctx.combine (eval ctx a) (eval ctx b)

abbrev Cache (α : Type) := List (Expr × α)

def lookup {α : Type} (c : Cache α) (e : Expr) : Option α :=
  (c.find? (fun p => decide (p.1 = e))).map Prod.snd

def Valid {α : Type} (ctx : Context α) (c : Cache α) : Prop :=
  ∀ p ∈ c, p.2 = eval ctx p.1

theorem lookup_sound {α : Type} (ctx : Context α) (c : Cache α) (hc : Valid ctx c)
    (e : Expr) (x : α) (h : lookup c e = some x) : x = eval ctx e := by
  unfold lookup at h
  cases hf : c.find? (fun p => decide (p.1 = e)) with
  | none => simp [hf] at h
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hb : decide (p.1 = e) = true := List.find?_some (p := fun q : Expr × α => decide (q.1 = e)) hf
    have he := of_decide_eq_true hb
    simp [hf] at h
    rw [← h, hc p hp, he]

/-- Insert only absent keys. Store each materialized value once. -/
def store {α : Type} (c : Cache α) (e : Expr) (v : α) : Cache α :=
  if (lookup c e).isSome then c else (e,v)::c

private theorem store_valid {α : Type} (ctx : Context α) (c : Cache α) (e : Expr) (v : α)
    (hc : Valid ctx c) (hv : v = eval ctx e) : Valid ctx (store c e v) := by
  unfold store
  split
  · exact hc
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hr
    · exact hv
    · exact hc p hr

private theorem lookup_store_self {α : Type} (c : Cache α) (e : Expr) (v : α)
    (h : lookup c e = none) : lookup (store c e v) e = some v := by
  unfold store
  rw [h]
  simp [lookup]

/-- Return the number of cache misses as a diagnostic; an already-cached
expression skips all descendant execution. -/
def run {α : Type} (ctx : Context α) : Expr → Cache α → α × Cache α × Nat
  | .input i, c =>
    let e := Expr.input i
    match lookup c e with
    | some v => (v,c,0)
    | none => let v := ctx.input i; (v,store c e v,1)
  | .apply op e, c =>
    let p := Expr.apply op e
    match lookup c p with
    | some v => (v,c,0)
    | none =>
      let (x,c',w) := run ctx e c
      let v := ctx.apply op x
      (v,store c' p v,w+1)
  | .combine a b, c =>
    let p := Expr.combine a b
    match lookup c p with
    | some v => (v,c,0)
    | none =>
      let (x,c',w) := run ctx a c
      let (y,c'',z) := run ctx b c'
      let v := ctx.combine x y
      (v,store c'' p v,w+z+1)

/-- The actual memoizing interpreter preserves values and cache invariants. -/
theorem run_sound {α : Type} (ctx : Context α) (e : Expr) (c : Cache α) (hc : Valid ctx c) :
    (run ctx e c).1 = eval ctx e ∧ Valid ctx (run ctx e c).2.1 := by
  induction e generalizing c with
  | input i =>
    cases h : lookup c (.input i) with
    | some v => exact ⟨by simpa only [run,h] using lookup_sound ctx c hc _ v h,by simpa only [run,h] using hc⟩
    | none =>
      simp only [run,h]
      exact ⟨rfl,store_valid ctx c _ _ hc rfl⟩
  | apply op e ih =>
    cases h : lookup c (.apply op e) with
    | some v => exact ⟨by simpa only [run,h] using lookup_sound ctx c hc _ v h,by simpa only [run,h] using hc⟩
    | none =>
      have he := ih c hc
      simp only [run,h]
      generalize run ctx e c = r at he ⊢
      obtain ⟨x,c',w⟩ := r
      change x = eval ctx e ∧ Valid ctx c' at he
      have hv : ctx.apply op x = eval ctx (.apply op e) := by simp [eval,he.1]
      exact ⟨hv,store_valid ctx c' _ _ he.2 hv⟩
  | combine a b ha hb =>
    cases h : lookup c (.combine a b) with
    | some v => exact ⟨by simpa only [run,h] using lookup_sound ctx c hc _ v h,by simpa only [run,h] using hc⟩
    | none =>
      have hx := ha c hc
      simp only [run,h]
      generalize run ctx a c = r at hx ⊢
      obtain ⟨x,c',w⟩ := r
      change x = eval ctx a ∧ Valid ctx c' at hx
      have hy := hb c' hx.2
      generalize run ctx b c' = r at hy ⊢
      obtain ⟨y,c'',z⟩ := r
      change y = eval ctx b ∧ Valid ctx c'' at hy
      have hv : ctx.combine x y = eval ctx (.combine a b) := by simp [eval,hx.1,hy.1]
      exact ⟨hv,store_valid ctx c'' _ _ hy.2 hv⟩

theorem cached_run {α : Type} (ctx : Context α) (e : Expr) (c : Cache α) (v : α)
    (h : lookup c e = some v) : run ctx e c = (v,c,0) := by
  cases e <;> simp only [run,h]

private theorem store_lookup {α : Type} (c : Cache α) (e : Expr) (v : α) :
    (lookup (store c e v) e).isSome = true := by
  cases h : lookup c e with
  | none => rw [lookup_store_self c e v h]; rfl
  | some u => simp [store,h]

/-- Every evaluated key remains available, so another request for it takes
zero cache misses in the same environment. -/
theorem run_cached {α : Type} (ctx : Context α) (e : Expr) (c : Cache α) :
    (lookup (run ctx e c).2.1 e).isSome = true := by
  cases e with
  | input i =>
    cases h : lookup c (.input i) with
    | some v => simp [run,h]
    | none => simp only [run,h]; exact store_lookup _ _ _
  | apply op e =>
    cases h : lookup c (.apply op e) with
    | some v => simp [run,h]
    | none => simp only [run,h]; exact store_lookup _ _ _
  | combine a b =>
    cases h : lookup c (.combine a b) with
    | some v => simp [run,h]
    | none => simp only [run,h]; exact store_lookup _ _ _

/-- Instantiate homogeneous vector operations with the compiled fixed kernels.
The active input table is scoped to one evaluation. -/
def vectorContext {K : Type} [Field K] [DecidableEq K] {n : Nat}
    (inputs : Nat → Vector K n) (operators : Nat → FixedCompiler.Kernel K n n) : Context (Vector K n) :=
  ⟨inputs,fun i x => FixedCompiler.run (operators i) x,
    fun x y => Vector.ofFn (fun i => x.get i + y.get i)⟩

#eval do
  let a : Matrix (Fin 3) (Fin 3) ℚ := fun i j => if i = j then 2 else 0
  let some e := FixedCompiler.select 1 1 1 a | throw (IO.userError "compile for memo")
  let ctx := vectorContext (fun _ => Vector.ofFn (fun _ => (1 : ℚ))) (fun _ => e.plan.kernel)
  let shared := Expr.apply 0 (.input 0)
  let term := Expr.combine shared shared
  let (v,c,w) := run ctx term []
  unless w == 3 && c.length == 3 && v.get 0 == 4 do throw (IO.userError "shared operator executed twice")
  let (v',_,w') := run ctx term c
  unless w' == 0 && v'.get 0 == 4 do throw (IO.userError "repeated query missed cache")
  IO.println "PASS memoized common operator execution fixtures"

end AxiomADResearch.SharedMemo
