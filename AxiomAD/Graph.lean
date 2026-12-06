import AxiomAD.Linear
import AxiomAD.Rewrite

/-! Lifted equation graph, symbolic semantics and verified AD through shared
intermediate registers. Arbitrary writes have well-defined sequential semantics;
the portable compiler separately enforces a topological SSA discipline. -/
namespace AxiomAD

inductive Op where
  | lit (c : Int)
  | add (a b : Nat)
  | mul (a b : Nat)
  | neg (a : Nat)
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited, Lean.ToJson, Lean.FromJson

namespace Op
variable {R : Type} [Lean.Grind.CommRing R]

def inputs : Op → List Nat
  | .lit _ => []
  | .add a b | .mul a b => [a,b]
  | .neg a => [a]

def asExpr (s : Env Expr) : Op → Expr
  | .lit c => .lit c
  | .add a b => .add (s a) (s b)
  | .mul a b => .mul (s a) (s b)
  | .neg a => .neg (s a)

def eval (x : Env R) : Op → R
  | .lit c => Expr.eval x (.lit c)
  | .add a b => x a + x b
  | .mul a b => x a * x b
  | .neg a => -x a

/-- The elemental sparse derivative row. Repeated inputs are intentional. -/
def row (x : Env R) : Op → Row R
  | .lit _ => []
  | .add a b => [(a,1),(b,1)]
  | .mul a b => [(a,x b),(b,x a)]
  | .neg a => [(a,-1)]

theorem eval_symbolic (op : Op) (s : Env Expr) (x : Env R) :
    Expr.eval x (asExpr s op) = eval (fun i => Expr.eval x (s i)) op := by
  cases op <;> rfl

theorem jet_symbolic (op : Op) (s : Env Expr) (x v : Env R) :
    (Expr.jet x v (asExpr s op)).2 =
      Row.apply (fun i => (Expr.jet x v (s i)).2)
        (row (fun i => Expr.eval x (s i)) op) := by
  cases op <;> simp [asExpr, Expr.jet, row, Row.apply, Expr.jet_primal] <;> grind
end Op

structure Instr where
  target : Nat
  op : Op
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToJson, Lean.FromJson

namespace Instr
variable {R : Type} [Lean.Grind.CommRing R]

def eval (i : Instr) (x : Env R) : Env R := write x i.target (i.op.eval x)
def symbolic (i : Instr) (s : Env Expr) : Env Expr := write s i.target (i.op.asExpr s)
def linearize (i : Instr) (x : Env R) : Local R := ⟨i.target, i.op.row x⟩

theorem eval_symbolic (i : Instr) (s : Env Expr) (x : Env R) :
    (fun j => Expr.eval x (i.symbolic s j)) = i.eval (fun j => Expr.eval x (s j)) := by
  funext j
  by_cases h : j = i.target
  · simp [symbolic, eval, write, h, Op.eval_symbolic]
  · simp [symbolic, eval, write, h]

theorem jet_symbolic (i : Instr) (s : Env Expr) (x v : Env R) :
    (fun j => (Expr.jet x v (i.symbolic s j)).2) =
      (i.linearize (fun j => Expr.eval x (s j))).forward
        (fun j => (Expr.jet x v (s j)).2) := by
  funext j
  by_cases h : j = i.target
  · simp [symbolic, linearize, Local.forward, write, h, Op.jet_symbolic]
  · simp [symbolic, linearize, Local.forward, write, h]
end Instr

namespace Program
variable {R : Type} [Lean.Grind.CommRing R]

def eval : List Instr → Env R → Env R
  | [], x => x
  | i :: rest, x => eval rest (i.eval x)

def symbolic : List Instr → Env Expr → Env Expr
  | [], s => s
  | i :: rest, s => symbolic rest (i.symbolic s)

/-- Save only elemental linearizations; shared primal operations run once. -/
def trace : List Instr → Env R → Env R × List (Local R)
  | [], x => (x, [])
  | i :: rest, x =>
    let (y, tail) := trace rest (i.eval x)
    (y, i.linearize x :: tail)

theorem trace_primal (p : List Instr) (x : Env R) : (trace p x).1 = eval p x := by
  induction p generalizing x <;> simp_all [trace, eval]

theorem eval_symbolic (p : List Instr) (s : Env Expr) (x : Env R) :
    (fun j => Expr.eval x (symbolic p s j)) = eval p (fun j => Expr.eval x (s j)) := by
  induction p generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [symbolic, eval]; rw [ih, Instr.eval_symbolic]

theorem jvp_symbolic (p : List Instr) (s : Env Expr) (x v : Env R) :
    (fun j => (Expr.jet x v (symbolic p s j)).2) =
      LinearPlan.forward (trace p (fun j => Expr.eval x (s j))).2
        (fun j => (Expr.jet x v (s j)).2) := by
  induction p generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [symbolic, trace, LinearPlan.forward]
    rw [ih, Instr.eval_symbolic, Instr.jet_symbolic]

/-- End-to-end reverse AD theorem for the actual executable trace and sparse
reverse algorithm. It works for any shared graph and any output seed row. -/
theorem vjp_symbolic (p : List Instr) (x v : Env R) (w : Row R) :
    Row.apply v (LinearPlan.reverse (trace p x).2 w) =
      Row.apply (fun j => (Expr.jet x v (symbolic p Expr.input j)).2) w := by
  rw [LinearPlan.reverse_sound, jvp_symbolic]
  rfl

end Program

/-- Serializable portable program: input slots followed by SSA registers. -/
structure Graph where
  inputCount : Nat
  instructions : Array Instr
  outputs : Array Nat
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToJson, Lean.FromJson

namespace Graph

def registerCount (g : Graph) : Nat := g.inputCount + g.instructions.size

/-- One write per register; operands must refer to earlier registers. -/
def validFrom (next : Nat) : List Instr → Bool
  | [] => true
  | i :: rest => decide (i.target = next) &&
      i.op.inputs.all (fun j => decide (j < next)) && validFrom (next + 1) rest

def valid (g : Graph) : Bool :=
  validFrom g.inputCount g.instructions.toList &&
    g.outputs.toList.all (fun j => decide (j < g.registerCount))

theorem validFrom_bounds (next : Nat) (p : List Instr) (h : validFrom next p = true) :
    ∀ i ∈ p, i.target < next + p.length ∧
      ∀ j ∈ i.op.inputs, j < next + p.length := by
  induction p generalizing next with
  | nil => simp
  | cons i rest ih =>
    simp [validFrom] at h
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · constructor
      · simp [h.1.1]
      · intro j hj
        have hj' := h.1.2 j hj
        simp; omega
    · obtain ⟨ht, hr⟩ := ih (next + 1) h.2 q hq
      constructor
      · simp; omega
      · intro j hj; have := hr j hj; simp; omega

theorem valid_bounds (g : Graph) (h : g.valid = true) :
    ∀ i ∈ g.instructions.toList, i.target < g.registerCount ∧
      ∀ j ∈ i.op.inputs, j < g.registerCount := by
  have h' : validFrom g.inputCount g.instructions.toList = true := by
    simp [valid] at h; exact h.1
  simpa [registerCount] using validFrom_bounds g.inputCount g.instructions.toList h'

theorem valid_outputs (g : Graph) (h : g.valid = true) :
    ∀ j ∈ g.outputs.toList, j < g.registerCount := by
  unfold valid at h
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j hj)

def expressions (g : Graph) : List Expr :=
  g.outputs.toList.map (Program.symbolic g.instructions.toList Expr.input)

/-- Exact, deliberately simple semantic certificate checker for the first
compiler. Expansion is a reference operation, not a production optimizer. -/
def check (g : Graph) (source : List Expr) : Bool :=
  g.valid && decide (g.expressions = source)

theorem check_sound {R : Type} [Lean.Grind.CommRing R]
    (g : Graph) (source : List Expr) (x : Env R) (h : g.check source = true) :
    g.outputs.toList.map (Program.eval g.instructions.toList x) = source.map (Expr.eval x) := by
  have he : g.expressions = source := by
    simp [check] at h; exact h.2
  rw [← he]
  simp only [expressions, List.map_map]
  congr 1
  funext i
  have hp := congrFun (Program.eval_symbolic g.instructions.toList Expr.input x) i
  exact hp.symm

theorem check_jets_sound {R : Type} [Lean.Grind.CommRing R]
    (g : Graph) (source : List Expr) (x v : Env R) (h : g.check source = true) :
    g.outputs.toList.map (fun i => Expr.jet x v (Program.symbolic g.instructions.toList Expr.input i)) =
      source.map (Expr.jet x v) := by
  have he : g.expressions = source := by simp [check] at h; exact h.2
  rw [← he]
  simp [expressions, List.map_map, Function.comp_def]

end Graph
end AxiomAD
