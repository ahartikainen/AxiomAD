import Mathlib.Data.Rat.Cast.Order

namespace AxiomADResearch.ExecutableOptimizationReference

/-! Independent executable L3 references for fixed-data folding and pure
    lane schedules. Native floating-point reassociation and machine SIMD
    instructions are deliberately not part of these claims. -/
inductive Expr where
  | input : Nat → Expr
  | literal : ℚ → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | div : Expr → Expr → Expr
  deriving Repr

def eval (env : Nat → Option ℚ) : Expr → Option ℚ
  | .input i => env i
  | .literal c => some c
  | .add a b => do pure ((← eval env a)+(← eval env b))
  | .sub a b => do pure ((← eval env a)-(← eval env b))
  | .mul a b => do pure ((← eval env a)*(← eval env b))
  | .div a b => do
    let x ← eval env a
    let y ← eval env b
    if y = 0 then none else some (x/y)

def fixed : Expr → Bool
  | .input _ => false
  | .literal _ => true
  | .add a b | .sub a b | .mul a b | .div a b => fixed a && fixed b

/-- Fixed expressions depend on no input, including a missing/inactive one. -/
theorem fixed_eval (e : Expr) (x y : Nat → Option ℚ) (h : fixed e = true) :
    eval x e = eval y e := by
  induction e with
  | input i => simp [fixed] at h
  | literal c => rfl
  | add a b ia ib | sub a b ia ib | mul a b ia ib | div a b ia ib =>
    simp [fixed,Bool.and_eq_true] at h
    simp only [eval,ia h.1,ib h.2]

/-- Never erase a failing constant subtree. Evaluation is eager and division
    by zero or a missing input remains a failure after the rewrite. -/
def collapse (e : Expr) : Expr :=
  if fixed e then
    match eval (fun _ => none) e with
    | some c => .literal c
    | none => e
  else e

theorem collapse_eval (e : Expr) (env : Nat → Option ℚ) :
    eval env (collapse e) = eval env e := by
  unfold collapse
  split
  next hf =>
    cases he : eval (fun _ => none) e with
    | none => rfl
    | some c =>
      change some c = eval env e
      rw [fixed_eval e env (fun _ => none) hf,he]
  next _ => rfl

def fold : Expr → Expr
  | .input i => .input i
  | .literal c => .literal c
  | .add a b => collapse (.add (fold a) (fold b))
  | .sub a b => collapse (.sub (fold a) (fold b))
  | .mul a b => collapse (.mul (fold a) (fold b))
  | .div a b => collapse (.div (fold a) (fold b))

/-- Universal exact-rational value and failure preservation. -/
theorem fold_eval (e : Expr) (env : Nat → Option ℚ) : eval env (fold e) = eval env e := by
  induction e <;> simp_all [fold,collapse_eval,eval]

theorem fold_failure (e : Expr) (env : Nat → Option ℚ) :
    eval env (fold e) = none ↔ eval env e = none := by rw [fold_eval]

theorem fold_success (e : Expr) (env : Nat → Option ℚ) (q : ℚ) :
    eval env (fold e) = some q ↔ eval env e = some q := by rw [fold_eval]

/-- A pure pointwise lane operation is evaluated in fixed-width full chunks
    followed by a scalar tail. No horizontal reduction is reassociated. -/
def chunks (f : α → β) (width : Nat) : Nat → List α → List β
  | 0, xs => xs.map f
  | n+1, xs => (xs.take width).map f ++ chunks f width n (xs.drop width)

theorem chunks_map (f : α → β) (width n : Nat) (xs : List α) :
    chunks f width n xs = xs.map f := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [chunks,ih,← List.map_append,List.take_append_drop]

def lanes (f : α → β) (width : Nat) (xs : List α) : Option (List β) :=
  if width = 0 then none else some (chunks f width (xs.length / width) xs)

theorem lanes_exact (f : α → β) (width : Nat) (xs : List α) :
    lanes f width xs = if width = 0 then none else some (xs.map f) := by
  simp [lanes,chunks_map]

theorem lanes_length (f : α → β) (width : Nat) (xs : List α) (ys : List β)
    (h : lanes f width xs = some ys) : ys.length = xs.length := by
  rw [lanes_exact] at h
  split at h
  · contradiction
  · cases h; simp

/-- This covers the actual list of per-lane outcomes, even if a lane fails;
    it does not assert that a hardware instruction has that outcome. -/
theorem lane_outcome_order (f : α → Option β) (width : Nat) (xs : List α)
    (ys : List (Option β)) (h : lanes f width xs = some ys) : ys = xs.map f := by
  rw [lanes_exact] at h
  split at h
  · contradiction
  · cases h; rfl

/-- Executable regression with both a constant fold and a retained error. -/
def fixture : Bool :=
  let e := Expr.add (.input 0) (.mul (.literal 2) (.literal 3))
  let bad := Expr.mul (.literal 0) (.div (.literal 1) (.literal 0))
  eval (fun _ => some 4) (fold e) == some 10 &&
    (eval (fun _ => none) (fold e)).isNone &&
    (eval (fun _ => none) (fold bad)).isNone &&
    lanes (fun n : Nat => n*n) 3 [1,2,3,4,5,6,7] == some [1,4,9,16,25,36,49] &&
    (lanes (fun n : Nat => n) 0 [1,2]).isNone

#eval if fixture then IO.println "PASS exact folding, failure preservation and chunk/tail scheduling"
  else throw (IO.userError "optimization reference fixture failed")

end AxiomADResearch.ExecutableOptimizationReference
