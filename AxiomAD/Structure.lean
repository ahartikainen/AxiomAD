import AxiomAD.Taylor
import AxiomAD.Compiler

/-! Model-family recognition and exact reformulation. The pairwise-moment
identity is an example of a change in algorithmic complexity, not just CSE. -/
namespace AxiomAD

namespace Poly1
variable {R : Type} [Lean.Grind.CommRing R]

theorem length_add_le (a b : Poly1 R) : (add a b).length ≤ max a.length b.length := by
  induction a generalizing b with
  | nil => simp [add]
  | cons c cs ih =>
    cases b with
    | nil => simp [add]
    | cons d ds =>
      have h := ih ds
      simp [add]; omega

@[simp] theorem length_scale (a : R) (p : Poly1 R) : (scale a p).length = p.length := by
  induction p <;> simp_all [scale]

theorem length_shift_le (p : Poly1 R) : (shift p).length ≤ p.length + 1 := by
  cases p <;> simp [shift]

theorem add_nil (p : Poly1 R) : add p [] = p := by cases p <;> rfl

theorem length_mul_le (a b : Poly1 R) : (mul a b).length ≤ a.length+b.length-1 := by
  induction a with
  | nil => simp [mul]
  | cons c cs ih =>
    cases cs with
    | nil => simp [mul, shift, add_nil]
    | cons d ds =>
      have h := length_add_le (scale c b) (shift (mul (d::ds) b))
      have hs := length_shift_le (mul (d::ds) b)
      rw [length_scale] at h
      change (add (scale c b) (shift (mul (d::ds) b))).length ≤ ds.length + 2 + b.length - 1
      simp only [List.length_cons] at ih
      omega
end Poly1

namespace Expr
variable {R : Type} [Lean.Grind.CommRing R]

theorem degree_sound (e : Expr) (x v : Env R) : (e.taylor x v).length ≤ e.degree+1 := by
  induction e with
  | lit c => simp [degree,taylor]
  | input i => simp [degree,taylor]
  | add a b ha hb =>
    have h := Poly1.length_add_le (a.taylor x v) (b.taylor x v)
    simp only [degree,taylor]; omega
  | mul a b ha hb =>
    have h := Poly1.length_mul_le (a.taylor x v) (b.taylor x v)
    simp only [degree,taylor]; omega
  | neg a ha => simpa [degree,taylor] using ha

inductive Family where
  | constant | affine | quadratic | polynomial (degreeBound : Nat)
  deriving Repr, DecidableEq, BEq

def family (e : Expr) : Family :=
  match e.degree with
  | 0 => .constant
  | 1 => .affine
  | 2 => .quadratic
  | k => .polynomial k

end Expr

namespace Moments
variable {R : Type} [Lean.Grind.CommRing R]

/-- The state holds count, sum and sum of squares. -/
structure Stats (R : Type) where
  count : R
  sum : R
  squares : R
  deriving Repr

def empty : Stats R := ⟨0,0,0⟩
def push (s : Stats R) (x : R) : Stats R := ⟨s.count+1,s.sum+x,s.squares+x*x⟩
def collect (xs : List R) : Stats R := xs.foldl push empty

def collectRec : List R → Stats R
  | [] => empty
  | x :: xs => push (collectRec xs) x

theorem push_comm (s : Stats R) (x y : R) : push (push s x) y = push (push s y) x := by
  cases s; simp [push]; constructor <;> grind

theorem fold_push (xs : List R) (s : Stats R) (x : R) :
    xs.foldl push (push s x) = push (xs.foldl push s) x := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons]; rw [push_comm s x y, ih]

theorem collect_eq (xs : List R) : collect xs = collectRec xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collect, collectRec, fold_push, ← ih]

def cross (x : R) : List R → R
  | [] => 0
  | y :: ys => (x-y)*(x-y) + cross x ys

def pairwise : List R → R
  | [] => 0
  | x :: xs => cross x xs + pairwise xs

def reduced (s : Stats R) : R := s.count*s.squares-s.sum*s.sum

theorem cross_moments (x : R) (xs : List R) :
    cross x xs = (collectRec xs).count*x*x - 2*x*(collectRec xs).sum + (collectRec xs).squares := by
  induction xs with
  | nil => simp [cross, collectRec, empty]; grind
  | cons y ys ih => simp [cross, collectRec, push, ih]; grind

theorem pairwise_moments (xs : List R) : pairwise xs = reduced (collect xs) := by
  rw [collect_eq]
  induction xs with
  | nil => simp [pairwise, reduced, collectRec, empty]; grind
  | cons x xs ih => simp [pairwise, collectRec, reduced, push, cross_moments, ih]; grind

/-- Recognized family with a linear-time evaluation rather than a pairwise loop. -/
def fastPairwise (xs : List R) : R := reduced (collect xs)

theorem fastPairwise_sound (xs : List R) : fastPairwise xs = pairwise xs :=
  (pairwise_moments xs).symm
end Moments

/-- Report structure and sharing before selecting an execution strategy. -/
structure Analysis where
  inputs : Nat
  outputs : Nat
  instructions : Nat
  localEdges : Nat
  sourceNodes : Nat
  degreeBounds : List Nat
  activeInputs : List (List Nat)
  deriving Repr

def analyze (g : CertifiedGraph) : Analysis :=
  ⟨g.graph.inputCount, g.graph.outputs.size, g.graph.instructions.size,
    g.graph.instructions.toList.foldl (fun n i => n + i.op.inputs.length) 0,
    g.source.foldl (fun n e => n+e.size) 0, g.source.map Expr.degree,
    g.source.map (fun e => (List.range g.graph.inputCount).filter (fun i => e.dependsOn i))⟩

inductive Mode where
  | forward | reverse
  deriving Repr, DecidableEq, BEq

/-- Initial cost heuristic for full Jacobian rows/columns. This is not a claim
of global optimality and does not materialize any Jacobian. -/
def chooseMode (inputDirections outputDirections : Nat) : Mode :=
  if inputDirections ≤ outputDirections then .forward else .reverse

end AxiomAD
