import AxiomAD.Graph
import Std.Data.HashMap

/-! Hash-consed multi-output compiler. The untrusted builder is validated by
an independent semantic certificate checker. -/
namespace AxiomAD

private structure Builder where
  inputCount : Nat
  instructions : Array Instr := #[]
  table : Std.HashMap Op Nat := {}

private def Builder.emit (b : Builder) (op : Op) : Nat × Builder :=
  match b.table[op]? with
  | some i => (i,b)
  | none =>
    let i := b.inputCount + b.instructions.size
    (i, { b with instructions := b.instructions.push ⟨i,op⟩,
                 table := b.table.insert op i })

private def compileExpr (b : Builder) : Expr → Except String (Nat × Builder)
  | .lit c => pure (b.emit (.lit c))
  | .input i => if i < b.inputCount then pure (i,b) else .error s!"Input {i} out of range"
  | .add a c => do
    let (i,b) ← compileExpr b a
    let (j,b) ← compileExpr b c
    pure (b.emit (.add i j))
  | .mul a c => do
    let (i,b) ← compileExpr b a
    let (j,b) ← compileExpr b c
    pure (b.emit (.mul i j))
  | .neg a => do
    let (i,b) ← compileExpr b a
    pure (b.emit (.neg i))

/-- Compile all requested outputs in one arena so all identical elementary
operations are shared. Use `compileChecked` for certificate validation. -/
def compile (inputCount : Nat) (source : List Expr) : Except String Graph := do
  let mut b : Builder := {inputCount}
  let mut outputs := #[]
  for e in source do
    let (i, next) ← compileExpr b e
    b := next
    outputs := outputs.push i
  return ⟨inputCount, b.instructions, outputs⟩

/-- The selected graph and the expressions against which it was certified. -/
structure CertifiedGraph where
  graph : Graph
  source : List Expr
  certificate : graph.check source = true

def certify (g : Graph) (source : List Expr) : Except String CertifiedGraph :=
  if h : g.check source = true then .ok ⟨g,source,h⟩
  else .error "Graph certificate rejected"

def compileChecked (inputCount : Nat) (source : List Expr) : Except String CertifiedGraph := do
  let g ← compile inputCount source
  certify g source

namespace CertifiedGraph
variable {R : Type} [Lean.Grind.CommRing R]

theorem value_sound (g : CertifiedGraph) (x : Env R) :
    g.graph.outputs.toList.map (Program.eval g.graph.instructions.toList x) =
      g.source.map (Expr.eval x) := Graph.check_sound g.graph g.source x g.certificate

end CertifiedGraph

/-- Verified bottom-up rewrite followed by shared DAG construction. -/
def compileOptimized (inputCount : Nat) (source : List Expr) : Except String CertifiedGraph :=
  compileChecked inputCount (source.map Expr.optimize)

theorem optimized_values_sound {R : Type} [Lean.Grind.CommRing R]
    (g : Graph) (source : List Expr) (x : Env R)
    (h : g.check (source.map Expr.optimize) = true) :
    g.outputs.toList.map (Program.eval g.instructions.toList x) = source.map (Expr.eval x) := by
  rw [Graph.check_sound g (source.map Expr.optimize) x h]
  simp [List.map_map, Function.comp_def, Expr.optimize_sound]

theorem optimized_jets_sound {R : Type} [Lean.Grind.CommRing R]
    (g : Graph) (source : List Expr) (x v : Env R)
    (h : g.check (source.map Expr.optimize) = true) :
    g.outputs.toList.map (fun i => Expr.jet x v (Program.symbolic g.instructions.toList Expr.input i)) =
      source.map (Expr.jet x v) := by
  rw [Graph.check_jets_sound g (source.map Expr.optimize) x v h]
  simp [List.map_map, Function.comp_def, Expr.optimize_jet]

end AxiomAD
