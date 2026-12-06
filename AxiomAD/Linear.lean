import AxiomAD.Expr

/-! Sparse linear operator algebra. A row is a sum of weighted input
coordinates; duplicates are allowed and their coefficients add. -/
namespace AxiomAD

abbrev Row (R : Type) := List (Nat × R)

def write (x : Env R) (k : Nat) (a : R) : Env R :=
  fun i => if i = k then a else x i

@[simp] theorem write_same (x : Env R) (k : Nat) (a : R) : write x k a k = a := by
  simp [write]

theorem write_other (x : Env R) (k i : Nat) (a : R) (h : i ≠ k) :
    write x k a i = x i := by simp [write, h]

namespace Row

variable {R : Type} [Lean.Grind.CommRing R]

def apply (x : Env R) : Row R → R
  | [] => 0
  | (i, a) :: rest => a * x i + apply x rest

def scale (a : R) : Row R → Row R
  | [] => []
  | (i,b) :: rest => (i,a*b) :: scale a rest

theorem apply_append (x : Env R) (a b : Row R) :
    apply x (a ++ b) = apply x a + apply x b := by
  induction a with
  | nil => simp [apply]; grind
  | cons p rest ih => rcases p with ⟨i,c⟩; simp [apply, ih]; grind

theorem apply_scale (x : Env R) (a : R) (r : Row R) :
    apply x (scale a r) = a * apply x r := by
  induction r with
  | nil => simp [apply, scale]; grind
  | cons p rest ih => rcases p with ⟨i,c⟩; simp [apply, scale, ih]; grind

/-- Merge a contribution into the first matching coordinate. -/
def insert (i : Nat) (a : R) : Row R → Row R
  | [] => [(i,a)]
  | (j,b) :: rest => if i = j then (j,a+b) :: rest else (j,b) :: insert i a rest

theorem apply_insert (x : Env R) (i : Nat) (a : R) (r : Row R) :
    apply x (insert i a r) = a * x i + apply x r := by
  induction r with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j,b⟩
    by_cases h : i = j
    · subst j; simp [insert, apply]; grind
    · simp [insert, apply, h, ih]; grind

/-- Coalesce duplicate coordinates. The list reference algorithm is deliberately
simple; a future Rust backend should use sparse scatter or a dense workspace. -/
def coalesce : Row R → Row R
  | [] => []
  | (i,a) :: rest => insert i a (coalesce rest)

theorem apply_coalesce (x : Env R) (r : Row R) :
    apply x (coalesce r) = apply x r := by
  induction r with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨i,a⟩; simp [coalesce, apply_insert, apply, ih]

/-- Remove exact zero coefficients, not merely numerically small entries. -/
def prune [DecidableEq R] : Row R → Row R
  | [] => []
  | (i,a) :: rest => if a = 0 then prune rest else (i,a) :: prune rest

theorem apply_prune [DecidableEq R] (x : Env R) (r : Row R) :
    apply x (prune r) = apply x r := by
  induction r with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i,a⟩
    by_cases h : a = 0
    · simp [prune, h, apply, ih]; grind
    · simp [prune, h, apply, ih]

/-- Replace a coordinate by a linear row (one sparse elimination step). -/
def substitute (k : Nat) (replacement : Row R) : Row R → Row R
  | [] => []
  | (i,a) :: rest =>
    let tail := substitute k replacement rest
    if i = k then scale a replacement ++ tail else (i,a) :: tail

theorem apply_substitute (x : Env R) (k : Nat) (replacement r : Row R) :
    apply x (substitute k replacement r) =
      apply (write x k (apply x replacement)) r := by
  induction r with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i,a⟩
    by_cases h : i = k
    · simp [substitute, h, apply_append, apply_scale, ih, apply, write]
    · simp [substitute, h, ih, apply, write]

end Row

/-- A local derivative writes one coordinate using a sparse linear operator. -/
structure Local (R : Type) where
  target : Nat
  row : Row R
  deriving Repr

namespace Local
variable {R : Type} [Lean.Grind.CommRing R]

def forward (s : Local R) (v : Env R) : Env R :=
  write v s.target (Row.apply v s.row)

def pullback (s : Local R) (w : Row R) : Row R :=
  Row.coalesce (Row.substitute s.target s.row w)

/-- Local JVP/VJP duality, including repeated operand indices. -/
theorem pullback_sound (s : Local R) (v : Env R) (w : Row R) :
    Row.apply v (s.pullback w) = Row.apply (s.forward v) w := by
  simp [pullback, forward, Row.apply_coalesce, Row.apply_substitute]

end Local

namespace LinearPlan
variable {R : Type} [Lean.Grind.CommRing R]

def forward : List (Local R) → Env R → Env R
  | [], v => v
  | s :: rest, v => forward rest (s.forward v)

def reverse : List (Local R) → Row R → Row R
  | [], w => w
  | s :: rest, w => s.pullback (reverse rest w)

/-- A complete sparse reverse sweep is the adjoint of the forward sweep. -/
theorem reverse_sound (steps : List (Local R)) (v : Env R) (w : Row R) :
    Row.apply v (reverse steps w) = Row.apply (forward steps v) w := by
  induction steps generalizing v with
  | nil => rfl
  | cons s rest ih => simp [reverse, forward, Local.pullback_sound, ih]

theorem forward_append (a b : List (Local R)) (v : Env R) :
    forward (a ++ b) v = forward b (forward a v) := by
  induction a generalizing v <;> simp_all [forward]

theorem reverse_append (a b : List (Local R)) (w : Row R) :
    reverse (a ++ b) w = reverse a (reverse b w) := by
  induction a <;> simp_all [reverse]

end LinearPlan
end AxiomAD
