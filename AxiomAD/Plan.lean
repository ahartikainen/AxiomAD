import AxiomAD.Runtime
import AxiomAD.Structure

/-! Cost-based selection of independently certified alternatives. The cost
model is replaceable; correctness does not depend on its quality. -/
namespace AxiomAD

inductive Candidate where
  | original | rewritten
  deriving Repr, DecidableEq, BEq

def Candidate.source (c : Candidate) (es : List Expr) : List Expr :=
  match c with | .original => es | .rewritten => es.map Expr.optimize

/-- Initial unit-cost model; count each DAG instruction exactly once. -/
def graphCost (g : Graph) : Nat := g.instructions.size

structure Plan where
  original : List Expr
  candidate : Candidate
  graph : Graph
  certificate : graph.check (candidate.source original) = true

def makePlan (source : List Expr) (candidate : Candidate) (graph : Graph) : Except String Plan :=
  if h : graph.check (candidate.source source) = true then .ok ⟨source,candidate,graph,h⟩
  else .error "Selected plan certificate rejected"

/-- Compare the original shared graph with a verified rewrite candidate. Never
select a strictly more expensive candidate under the current cost model. -/
def compileBest (inputCount : Nat) (source : List Expr) : Except String Plan := do
  let raw ← compile inputCount source
  let rewritten ← compile inputCount (Candidate.rewritten.source source)
  if graphCost rewritten < graphCost raw then makePlan source .rewritten rewritten
  else makePlan source .original raw

namespace Plan
variable {R : Type} [Lean.Grind.CommRing R]

def prepare (p : Plan) : PreparedGraph :=
  ⟨p.graph, (Bool.and_eq_true_iff.mp p.certificate).1⟩

theorem values_sound (p : Plan) (x : Env R) :
    p.graph.outputs.toList.map (Program.eval p.graph.instructions.toList x) =
      p.original.map (Expr.eval x) := by
  cases p with
  | mk es c g cert =>
    cases c with
    | original => exact Graph.check_sound g es x cert
    | rewritten => exact optimized_values_sound g es x cert

theorem jets_sound (p : Plan) (x v : Env R) :
    p.graph.outputs.toList.map (fun i => Expr.jet x v (Program.symbolic p.graph.instructions.toList Expr.input i)) =
      p.original.map (Expr.jet x v) := by
  cases p with
  | mk es c g cert =>
    cases c with
    | original => exact Graph.check_jets_sound g es x v cert
    | rewritten => exact optimized_jets_sound g es x v cert
end Plan
end AxiomAD
