import AxiomAD.Compiler
import AxiomAD.Dense

/-! Validated portable execution and end-to-end array refinement. -/
namespace AxiomAD

namespace Op
variable {R : Type} [Lean.Grind.CommRing R]

theorem row_bounded (op : Op) (x : Env R) (n : Nat)
    (h : ∀ j ∈ op.inputs, j < n) : Dense.boundedRow (op.row x) n := by
  cases op <;> simp [row, inputs, Dense.boundedRow] at * <;> grind
end Op

namespace Program
variable {R : Type} [Lean.Grind.CommRing R]

theorem trace_bounded (p : List Instr) (x : Env R) (n : Nat)
    (h : ∀ i ∈ p, i.target < n ∧ ∀ j ∈ i.op.inputs, j < n) :
    ∀ s ∈ (trace p x).2, Dense.boundedLocal s n := by
  induction p generalizing x with
  | nil => simp [trace]
  | cons i rest ih =>
    intro s hs
    simp only [trace, List.mem_cons] at hs
    rcases hs with rfl | hs
    · have hi := h i (by simp)
      exact ⟨hi.1, Op.row_bounded i.op x n hi.2⟩
    · exact ih (i.eval x) (fun j hj => h j (by simp [hj])) s hs
end Program

namespace Dense
variable {R : Type} [Lean.Grind.CommRing R]

/-- Forward sensitivity in a fixed-size workspace. -/
def forward (p : List (Local R)) (a : Array R) : Array R :=
  p.foldl (fun a s => put a s.target (Row.apply (read a) s.row)) a

@[simp] theorem size_forward (p : List (Local R)) (a : Array R) : (forward p a).size = a.size := by
  induction p generalizing a with
  | nil => rfl
  | cons s rest ih =>
    change (forward rest (put a s.target (Row.apply (read a) s.row))).size = a.size
    rw [ih, size_put]

theorem forward_refines (p : List (Local R)) (a : Array R)
    (h : ∀ s ∈ p, s.target < a.size) :
    read (forward p a) = LinearPlan.forward p (read a) := by
  induction p generalizing a with
  | nil => rfl
  | cons s rest ih =>
    let b := put a s.target (Row.apply (read a) s.row)
    have hb : ∀ t ∈ rest, t.target < b.size := by
      intro t ht; simpa [b] using h t (by simp [ht])
    change read (forward rest b) = LinearPlan.forward rest (s.forward (read a))
    rw [ih b hb, read_put _ _ _ (h s (by simp))]
    rfl

/-- Value-only array evaluation avoids allocating a derivative trace. -/
def eval (p : List Instr) (a : Array R) : Array R :=
  p.foldl (fun a i => put a i.target (i.op.eval (read a))) a

theorem eval_refines (p : List Instr) (a : Array R)
    (h : ∀ i ∈ p, i.target < a.size) :
    read (eval p a) = Program.eval p (read a) := by
  induction p generalizing a with
  | nil => rfl
  | cons i rest ih =>
    let b := put a i.target (i.op.eval (read a))
    have hb : ∀ j ∈ rest, j.target < b.size := by
      intro j hj; simpa [b] using h j (by simp [hj])
    change read (eval rest b) = Program.eval rest (i.eval (read a))
    rw [ih b hb, read_put _ _ _ (h i (by simp))]
    rfl
end Dense

namespace Graph
variable {R : Type} [Lean.Grind.CommRing R]

def vjpWorkspace (g : Graph) (a : Array R) (w : Row R) : Array R × Array R :=
  let (b,p) := Dense.trace g.instructions.toList a
  (b, Dense.reverse p (Dense.seed a.size w))

def jvpWorkspace (g : Graph) (a v : Array R) : Array R × Array R :=
  let (b,p) := Dense.trace g.instructions.toList a
  (b, Dense.forward p v)

/-- Complete array-backed reverse correctness theorem. Each computed adjoint
is the formal directional derivative of the weighted symbolic outputs. -/
theorem vjpWorkspace_sound (g : Graph) (a : Array R) (w : Row R)
    (hg : g.valid = true) (ha : a.size = g.registerCount)
    (hw : Dense.boundedRow w a.size) (j : Nat) :
    Dense.read (g.vjpWorkspace a w).2 j =
      Row.apply (fun k => (Expr.jet (Dense.read a) (Dense.delta j)
        (Program.symbolic g.instructions.toList Expr.input k)).2) w := by
  have h := g.valid_bounds hg
  have hi : ∀ i ∈ g.instructions.toList, i.target < a.size := by
    intro i hi; rw [ha]; exact (h i hi).1
  have htr := Dense.trace_refines g.instructions.toList a hi
  have hp := congrArg Prod.snd htr
  have hb : ∀ s ∈ (Dense.trace g.instructions.toList a).2,
      Dense.boundedLocal s (Dense.seed a.size w).size := by
    rw [hp, Dense.size_seed, ha]
    exact Program.trace_bounded _ _ _ h
  have hr := Dense.reverse_refines (Dense.trace g.instructions.toList a).2
    (Dense.seed a.size w) w (Dense.seed_refines a.size w hw) hb j
  change Dense.read (Dense.reverse (Dense.trace g.instructions.toList a).2 (Dense.seed a.size w)) j = _
  rw [hr, hp]
  exact Program.vjp_symbolic g.instructions.toList (Dense.read a) (Dense.delta j) w

theorem jvpWorkspace_sound (g : Graph) (a v : Array R)
    (hg : g.valid = true) (ha : a.size = g.registerCount) (hv : v.size = a.size) :
    Dense.read (g.jvpWorkspace a v).2 =
      (fun j => (Expr.jet (Dense.read a) (Dense.read v)
        (Program.symbolic g.instructions.toList Expr.input j)).2) := by
  have h := g.valid_bounds hg
  have hi : ∀ i ∈ g.instructions.toList, i.target < a.size := by
    intro i hi; rw [ha]; exact (h i hi).1
  have hp := congrArg Prod.snd (Dense.trace_refines g.instructions.toList a hi)
  have hb : ∀ s ∈ (Dense.trace g.instructions.toList a).2, s.target < v.size := by
    rw [hp, hv, ha]
    intro s hs; exact (Program.trace_bounded _ _ _ h s hs).1
  change Dense.read (Dense.forward (Dense.trace g.instructions.toList a).2 v) = _
  rw [Dense.forward_refines _ _ hb, hp, Program.jvp_symbolic]
  rfl

theorem vjpWorkspace_primal (g : Graph) (a : Array R) (w : Row R)
    (hg : g.valid = true) (ha : a.size = g.registerCount) :
    Dense.read (g.vjpWorkspace a w).1 = Program.eval g.instructions.toList (Dense.read a) := by
  have hi : ∀ i ∈ g.instructions.toList, i.target < a.size := by
    intro i hi; rw [ha]; exact (g.valid_bounds hg i hi).1
  have he := congrArg Prod.fst (Dense.trace_refines g.instructions.toList a hi)
  exact he.trans (Program.trace_primal _ _)
end Graph

/-- Validate once, execute repeatedly without rechecking the graph. -/
structure PreparedGraph where
  graph : Graph
  valid : graph.valid = true

def prepare (g : Graph) : Except String PreparedGraph :=
  if h : g.valid = true then .ok ⟨g,h⟩ else .error "Invalid graph: register, operand or output bounds"

def CertifiedGraph.prepare (g : CertifiedGraph) : PreparedGraph :=
  ⟨g.graph, (Bool.and_eq_true_iff.mp g.certificate).1⟩

namespace PreparedGraph
variable {R : Type} [Lean.Grind.CommRing R]

def workspace (p : PreparedGraph) (x : Array R) : Array R :=
  x ++ Array.replicate p.graph.instructions.size 0

def values (p : PreparedGraph) (a : Array R) : Array R :=
  p.graph.outputs.map (Dense.read a)

def checkInputs (p : PreparedGraph) (x : Array R) : Except String Unit :=
  if x.size = p.graph.inputCount then .ok () else .error "Incorrect input count"

def value (p : PreparedGraph) (x : Array R) : Except String (Array R) := do
  p.checkInputs x
  return p.values (Dense.eval p.graph.instructions.toList (p.workspace x))

def valueAndVjp (p : PreparedGraph) (x w : Array R) : Except String (Array R × Array R) := do
  p.checkInputs x
  if w.size != p.graph.outputs.size then throw "Incorrect output seed count"
  let seeds := List.zip p.graph.outputs.toList w.toList
  let (b, adj) := p.graph.vjpWorkspace (p.workspace x) seeds
  return (p.values b, adj.extract 0 p.graph.inputCount)

def valueAndJvp (p : PreparedGraph) (x v : Array R) : Except String (Array R × Array R) := do
  p.checkInputs x
  p.checkInputs v
  let (b, tangent) := p.graph.jvpWorkspace (p.workspace x) (p.workspace v)
  return (p.values b, p.values tangent)

def valueAndGrad (p : PreparedGraph) (x : Array R) : Except String (R × Array R) := do
  if p.graph.outputs.size != 1 then throw "Gradient requires exactly one output"
  let (v,g) ← p.valueAndVjp x #[1]
  return (v.getD 0 0, g)
end PreparedGraph
end AxiomAD
