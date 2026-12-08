import TypedScalarGraph

namespace AxiomADResearch.TypedGraphAdmission
open TypedScalarGraph

/-- The raw index is relative to the newest register. Earlier registers
    are reached by traversing `there`. -/
def index : Ref Γ t → Nat
  | .here => 0
  | .there r => index r + 1

theorem index_bound (r : Ref Γ t) : index r < Γ.length := by
  induction r with
  | here => simp [index]
  | there r ih => simp [index]; omega

/-- Recover a typed reference from an untrusted integer index. -/
def lookup : (Γ : List Ty) → Nat → Option (Σ t, Ref Γ t)
  | [], _ => none
  | t :: _, 0 => some ⟨t,.here⟩
  | _ :: Γ, n+1 => (lookup Γ n).map (fun ⟨t,r⟩ => ⟨t,.there r⟩)

theorem lookup_index (Γ : List Ty) (i : Nat) (r : Σ t, Ref Γ t)
    (h : lookup Γ i = some r) : index r.2 = i := by
  induction Γ generalizing i with
  | nil => simp [lookup] at h
  | cons t Γ ih =>
    cases i with
    | zero =>
      simp only [lookup, Option.some.injEq] at h
      subst r
      rfl
    | succ i =>
      cases hl : lookup Γ i with
      | none => simp [lookup, hl] at h
      | some v =>
        simp only [lookup, hl, Option.map_some, Option.some.injEq] at h
        subst r
        exact congrArg (· + 1) (ih i v hl)

theorem lookup_roundtrip (r : Ref Γ t) : lookup Γ (index r) = some ⟨t,r⟩ := by
  induction r with
  | here => rfl
  | there r ih => simp [index, lookup, ih]

def readAs (Γ : List Ty) (t : Ty) (i : Nat) : Option (Ref Γ t) := do
  let ⟨s,r⟩ ← lookup Γ i
  if h : s = t then some (h ▸ r) else none

theorem readAs_roundtrip (r : Ref Γ t) : readAs Γ t (index r) = some r := by
  simp [readAs, lookup_roundtrip]

theorem readAs_index (Γ : List Ty) (t : Ty) (i : Nat) (r : Ref Γ t)
    (h : readAs Γ t i = some r) : index r = i := by
  unfold readAs at h
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
  rcases v with ⟨s,v⟩
  change (if he : s = t then some (he ▸ v) else none) = some r at h
  split at h
  next he =>
    subst s
    simp only [Option.some.injEq] at h
    subst r
    exact lookup_index Γ i ⟨t,v⟩ hv
  next _ => contradiction

theorem readAs_bound (Γ : List Ty) (t : Ty) (i : Nat) (r : Ref Γ t)
    (h : readAs Γ t i = some r) : i < Γ.length := by
  rw [← readAs_index Γ t i r h]
  exact index_bound r

/-- A raw typed wire fragment, deliberately distinct from the V3 wire
    format. Cast and category cardinality are explicit. -/
inductive Wire where
  | integer (v : Int)
  | boolean (v : Bool)
  | category (n i : Nat)
  | realAdd (a b : Nat)
  | realMul (a b : Nat)
  | realNeg (a : Nat)
  | intAdd (a b : Nat)
  | castInt (a : Nat)
  | catEq (n a b : Nat)
  | boolNot (a : Nat)
  | select (t : Ty) (c a b : Nat)
  deriving Repr

def regAs (Γ : List Ty) (t : Ty) (i : Nat) : Option (Expr Γ t) :=
  (readAs Γ t i).map Expr.reg

def admit (Γ : List Ty) : Wire → Option (Σ t, Expr Γ t)
  | .integer v => some ⟨.integer,.lit v⟩
  | .boolean v => some ⟨.boolean,.lit v⟩
  | .category n i => if h : i < n then some ⟨.category n,.lit ⟨i,h⟩⟩ else none
  | .realAdd a b => do pure ⟨.real,.add (← regAs Γ .real a) (← regAs Γ .real b)⟩
  | .realMul a b => do pure ⟨.real,.mul (← regAs Γ .real a) (← regAs Γ .real b)⟩
  | .realNeg a => do pure ⟨.real,.neg (← regAs Γ .real a)⟩
  | .intAdd a b => do pure ⟨.integer,.iadd (← regAs Γ .integer a) (← regAs Γ .integer b)⟩
  | .castInt a => do pure ⟨.real,.intReal (← regAs Γ .integer a)⟩
  | .catEq n a b => do pure ⟨.boolean,.catEq (← regAs Γ (.category n) a) (← regAs Γ (.category n) b)⟩
  | .boolNot a => do pure ⟨.boolean,.not (← regAs Γ .boolean a)⟩
  | .select t c a b => do pure ⟨t,.select (← regAs Γ .boolean c) (← regAs Γ t a) (← regAs Γ t b)⟩

def compile (Γ : List Ty) : List Wire → Option (Σ Δ, Tape Γ Δ)
  | [] => some ⟨Γ,.done⟩
  | w :: ws => do
    let ⟨t,e⟩ ← admit Γ w
    let ⟨Δ,tape⟩ ← compile (t :: Γ) ws
    pure ⟨Δ,.step e tape⟩

/-- Every successful compile has exactly one new register per instruction.
    Together with the dependent type, this rules out malformed forward
    references and type mismatches, without dynamic checks in eval. -/
theorem compile_length (Γ : List Ty) (ws : List Wire) (out : Σ Δ, Tape Γ Δ)
    (h : compile Γ ws = some out) : out.1.length = Γ.length + ws.length := by
  induction ws generalizing Γ with
  | nil =>
    simp only [compile, Option.some.injEq] at h
    subst out
    simp
  | cons w ws ih =>
    simp only [compile] at h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    rcases v with ⟨t,e⟩
    obtain ⟨v,hr,h⟩ := Option.bind_eq_some_iff.mp h
    rcases v with ⟨Δ,tape⟩
    cases h
    have hl := ih (t :: Γ) ⟨Δ,tape⟩ hr
    simp at hl ⊢
    omega

theorem reject_wrong_category (Γ : List Ty) (n i : Nat) (h : n ≤ i) :
    admit Γ (.category n i) = none := by simp [admit, Nat.not_lt.mpr h]

theorem reject_missing_register (Γ : List Ty) (i : Nat) (h : Γ.length ≤ i) :
    readAs Γ t i = none := by
  cases hr : readAs Γ t i with
  | none => rfl
  | some r => exact False.elim (Nat.not_lt.mpr h (readAs_bound Γ t i r hr))

-- All of these check the parser, not merely a handwritten typed program.
example : (compile [] [.integer 3,.castInt 0,.realMul 0 0]).isSome = true := by decide
example : (compile [] [.integer 3,.realMul 0 0]).isSome = false := by decide
example : (compile [.real] [.realAdd 0 1]).isSome = false := by decide
example : (compile [] [.category 2 2]).isSome = false := by decide
example : (compile [.category 2,.category 3] [.catEq 2 0 1]).isSome = false := by decide
example : (compile [.boolean,.real,.integer] [.select .real 0 1 2]).isSome = false := by decide
example : (compile [.boolean,.real,.real] [.select .real 0 1 2]).isSome = true := by decide

end AxiomADResearch.TypedGraphAdmission
