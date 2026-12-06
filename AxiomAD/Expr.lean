import Lean

/-! Exact scalar polynomial IR and first-order semantics.
All identities here concern a commutative ring, not floating-point arithmetic. -/
namespace AxiomAD

abbrev Env (R : Type) := Nat → R

inductive Expr where
  | lit (c : Int)
  | input (i : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

namespace Expr

variable {R : Type} [Lean.Grind.CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

def eval (x : Env R) : Expr → R
  | .lit c => Int.cast c
  | .input i => x i
  | .add a b => eval x a + eval x b
  | .mul a b => eval x a * eval x b
  | .neg a => -eval x a

def size : Expr → Nat
  | .lit _ | .input _ => 1
  | .add a b | .mul a b => 1 + a.size + b.size
  | .neg a => 1 + a.size

/-- Conservative dependency predicate; cancellation is not assumed. -/
def dependsOn (i : Nat) : Expr → Bool
  | .lit _ => false
  | .input j => i == j
  | .add a b | .mul a b => a.dependsOn i || b.dependsOn i
  | .neg a => a.dependsOn i

/-- Conservative polynomial degree bound. -/
def degree : Expr → Nat
  | .lit _ => 0
  | .input _ => 1
  | .add a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree
  | .neg a => a.degree

/-- Substitute inputs simultaneously; supports lifting, inlining and reformulation. -/
def subst (s : Nat → Expr) : Expr → Expr
  | .lit c => .lit c
  | .input i => s i
  | .add a b => .add (a.subst s) (b.subst s)
  | .mul a b => .mul (a.subst s) (b.subst s)
  | .neg a => .neg (a.subst s)

theorem eval_subst (e : Expr) (s : Nat → Expr) (x : Env R) :
    eval x (e.subst s) = eval (fun i => eval x (s i)) e := by
  induction e <;> simp_all [subst, eval]

/-- Exact directional derivative expression for arbitrary symbolic input seeds. -/
def directional (v : Nat → Expr) : Expr → Expr
  | .lit _ => .lit 0
  | .input i => v i
  | .add a b => .add (a.directional v) (b.directional v)
  | .mul a b => .add (.mul (a.directional v) b) (.mul a (b.directional v))
  | .neg a => .neg (a.directional v)

def deriveAt (i : Nat) (e : Expr) : Expr :=
  e.directional (fun j => .lit (if i = j then 1 else 0))

/-- Executable forward-mode reference: primal and tangent in one traversal. -/
def jet (x v : Env R) : Expr → R × R
  | .lit c => (Int.cast c, 0)
  | .input i => (x i, v i)
  | .add a b =>
    let (p, dp) := jet x v a
    let (q, dq) := jet x v b
    (p + q, dp + dq)
  | .mul a b =>
    let (p, dp) := jet x v a
    let (q, dq) := jet x v b
    (p * q, dp * q + p * dq)
  | .neg a =>
    let (p, dp) := jet x v a
    (-p, -dp)

theorem jet_primal (e : Expr) (x v : Env R) : (jet x v e).1 = eval x e := by
  induction e <;> simp_all [jet, eval]

theorem directional_correct (e : Expr) (x : Env R) (v : Nat → Expr) :
    eval x (e.directional v) = (jet x (fun i => eval x (v i)) e).2 := by
  induction e <;> simp_all [directional, eval, jet, jet_primal]
  exact Lean.Grind.Ring.intCast_ofNat 0

/-- Independent algebraic specification: a first-order Taylor expansion with
an exact remainder divisible by t². It holds for every scalar t. -/
theorem jet_expansion (e : Expr) (x v : Env R) (t : R) :
    ∃ r : R, eval (fun i => x i + t * v i) e =
      eval x e + t * (jet x v e).2 + t * t * r := by
  induction e with
  | lit c => exact ⟨0, by simp [eval, jet]; grind⟩
  | input i => exact ⟨0, by simp [eval, jet]; grind⟩
  | add a b ha hb =>
    obtain ⟨ra, ha⟩ := ha
    obtain ⟨rb, hb⟩ := hb
    refine ⟨ra + rb, ?_⟩
    simp [eval, jet, ha, hb]
    grind
  | mul a b ha hb =>
    obtain ⟨ra, ha⟩ := ha
    obtain ⟨rb, hb⟩ := hb
    let p := eval x a
    let q := eval x b
    let dp := (jet x v a).2
    let dq := (jet x v b).2
    refine ⟨ra*q + p*rb + dp*dq + t*(dp*rb+ra*dq) + t*t*ra*rb, ?_⟩
    simp [eval, jet, ha, hb, jet_primal, p, q, dp, dq]
    grind
  | neg a ha =>
    obtain ⟨ra, ha⟩ := ha
    refine ⟨-ra, ?_⟩
    simp [eval, jet, ha]
    grind

/-- If inputs agree on dependencies, values agree. -/
theorem eval_congr_dependencies (e : Expr) (x y : Env R)
    (h : ∀ i, e.dependsOn i = true → x i = y i) : eval x e = eval y e := by
  induction e with
  | lit c => rfl
  | input i => exact h i (by simp [dependsOn])
  | add a b ha hb =>
    simp only [eval]
    rw [ha (fun i hi => h i (by simp [dependsOn, hi])),
        hb (fun i hi => h i (by simp [dependsOn, hi]))]
  | mul a b ha hb =>
    simp only [eval]
    rw [ha (fun i hi => h i (by simp [dependsOn, hi])),
        hb (fun i hi => h i (by simp [dependsOn, hi]))]
  | neg a ha => simp [eval, ha (fun i hi => h i (by simpa [dependsOn] using hi))]

/-- A missing dependency implies an exactly zero deriveAt derivative. -/
theorem partial_zero_of_independent (e : Expr) (x : Env R) (i : Nat)
    (h : e.dependsOn i = false) : eval x (e.deriveAt i) = 0 := by
  induction e with
  | lit c => simp [deriveAt, directional, eval]; grind
  | input j =>
    simp [dependsOn] at h
    simp [deriveAt, directional, eval, h]
    grind
  | add a b ha hb =>
    simp [dependsOn, Bool.or_eq_false_iff] at h
    change eval x (a.deriveAt i) + eval x (b.deriveAt i) = 0
    rw [ha h.1, hb h.2]; grind
  | mul a b ha hb =>
    simp [dependsOn, Bool.or_eq_false_iff] at h
    change eval x (a.deriveAt i) * eval x b + eval x a * eval x (b.deriveAt i) = 0
    rw [ha h.1, hb h.2]; grind
  | neg a ha =>
    change -eval x (a.deriveAt i) = 0
    rw [ha (by simpa [dependsOn] using h)]; grind

end Expr
end AxiomAD
