import AxiomAD.Atlas
import AxiomAD.Plan

/-! Bounded multi-objective search. Candidate generators are deliberately
outside the proof boundary. Only equivalence-checked graphs may enter the
beam; the final plan also carries a checked cost bound. -/
namespace AxiomAD

structure SearchConfig where
  limits : PolyLimits := {}
  weights : GraphMetrics.Weights := {}
  maxRounds : Nat := 2
  beamWidth : Nat := 4
  maxWindow : Nat := 5
  maxCutAttempts : Nat := 128
  maxCandidates : Nat := 256
  deriving Repr

structure SearchCandidate where
  label : String
  graph : Graph
  metrics : GraphMetrics
  deriving Repr

namespace SearchCandidate

def make (name : String) (g : Graph) : SearchCandidate := ⟨name,g,GraphMetrics.ofGraph g⟩
def cost (c : SearchCandidate) (w : GraphMetrics.Weights) : Nat := c.metrics.cost w
end SearchCandidate

structure SearchState where
  beam : List SearchCandidate
  seen : Std.HashMap GraphMetrics (List Graph) := {}
  checked : Nat := 0
  accepted : Nat := 0
  rejected : Nat := 0

/- Use a separate seen set from the beam so repeated candidates do not consume
all of the certificate budget. Equality checks are exact, not hash-only. -/
namespace SearchState

def consider (cfg : SearchConfig) (original : Graph) (s : SearchState)
    (label : String) (g : Graph) : SearchState := Id.run do
  if s.checked ≥ cfg.maxCandidates || g.registerCount > cfg.limits.maxRegisters then return s
  let c := SearchCandidate.make label g
  let old := s.seen.getD c.metrics []
  if old.contains g then return s
  let next := {s with checked := s.checked+1,seen := s.seen.insert c.metrics (g::old)}
  if !PolyGraph.equivalent cfg.limits original g then
    return {next with rejected := next.rejected+1}
  -- The beam includes costlier alternatives when there is space. The final
  -- selection is still bounded by the original score.
  let ordered := (c::next.beam).mergeSort (fun a b => a.cost cfg.weights ≤ b.cost cfg.weights)
  return {next with accepted := next.accepted+1,beam := ordered.take (max 1 cfg.beamWidth)}

end SearchState

structure GraphPlan where
  original : PreparedGraph
  selected : PreparedGraph
  label : String
  limits : PolyLimits
  weights : GraphMetrics.Weights
  certificate : original.graph = selected.graph ∨
    PolyGraph.equivalent limits original.graph selected.graph = true
  costBound : (GraphMetrics.ofGraph selected.graph).cost weights ≤
    (GraphMetrics.ofGraph original.graph).cost weights
  checked : Nat
  accepted : Nat
  rejected : Nat

namespace GraphPlan
variable {R : Type} [Lean.Grind.CommRing R]

def prepare (p : GraphPlan) : PreparedGraph := p.selected

theorem values_sound (p : GraphPlan) (x : Env R) :
    p.selected.graph.outputs.toList.map (Program.eval p.selected.graph.instructions.toList x) =
      p.original.graph.outputs.toList.map (Program.eval p.original.graph.instructions.toList x) := by
  rcases p.certificate with h | h
  · rw [h]
  · exact (PolyGraph.equivalent_values p.limits _ _ x h).symm

theorem jets_sound (p : GraphPlan) (x v : Env R) :
    p.selected.graph.expressions.map (Expr.jet x v) = p.original.graph.expressions.map (Expr.jet x v) := by
  rcases p.certificate with h | h
  · rw [h]
  · exact (PolyGraph.equivalent_jets p.limits _ _ x v h).symm

end GraphPlan

namespace GraphSearch

def finish (cfg : SearchConfig) (p : PreparedGraph) (state : SearchState) : GraphPlan := Id.run do
  let fallback : GraphPlan := ⟨p,p,"original",cfg.limits,cfg.weights,Or.inl rfl,Nat.le_refl _,
    state.checked,state.accepted,state.rejected⟩
  let some best := state.beam.head? | return fallback
  let g := best.graph
  if hc : (GraphMetrics.ofGraph g).cost cfg.weights ≤ (GraphMetrics.ofGraph p.graph).cost cfg.weights then
    if hv : g.valid = true then
      if he : PolyGraph.equivalent cfg.limits p.graph g = true then
        return ⟨p,⟨g,hv⟩,best.label,cfg.limits,cfg.weights,Or.inr he,hc,
          state.checked,state.accepted,state.rejected⟩
  return fallback

/-- Recognize full-graph structure, then search bounded topological cuts. A
local atlas match may introduce new nodes; global dead code and CSE are
recomputed, so sharing outside the cut is included in the cost. -/
def optimize (g : Graph) (atlas : Option GraphAtlas := none)
    (cfg : SearchConfig := {}) : Except String GraphPlan := do
  let p ← prepare g
  let initial := SearchCandidate.make "original" g
  let mut s : SearchState := {beam := [initial],seen := ({} : Std.HashMap GraphMetrics (List Graph)).insert initial.metrics [g]}
  let some sig := PolyGraph.signature cfg.limits g | return finish cfg p s
  if let some pruned := GraphEdit.prune g then s := s.consider cfg g "prune-and-share" pruned
  -- Avoid expanding a bounded polynomial signature into an unbounded total
  -- number of scalar nodes across many outputs.
  let sizeEstimate := sig.foldl (fun n poly => n+poly.foldl (fun k (m,_) => k+m.length+3) 0) 0
  if sizeEstimate ≤ 4*cfg.limits.maxRegisters then
    for (name,candidate) in Families.candidates g.inputCount sig do
      s := s.consider cfg g name candidate
  if let some a := atlas then
    for h in a.lookup cfg.limits g do s := s.consider cfg g "atlas-whole" h
    let mut attempts := 0
    for _ in [:cfg.maxRounds] do
      let round := s.beam
      for parent in round do
        for i in parent.graph.instructions.toList.reverse do
          for width in [1:cfg.maxWindow+1] do
            if attempts ≥ cfg.maxCutAttempts || s.checked ≥ cfg.maxCandidates then break
            attempts := attempts+1
            if let some c := GraphEdit.cut parent.graph i.target width then
              for h in a.lookup cfg.limits c.graph do
                if let some next := GraphEdit.replace parent.graph c h then
                  s := s.consider cfg g s!"atlas-cut-{width}" next
          if attempts ≥ cfg.maxCutAttempts || s.checked ≥ cfg.maxCandidates then break
        if attempts ≥ cfg.maxCutAttempts || s.checked ≥ cfg.maxCandidates then break
      if attempts ≥ cfg.maxCutAttempts || s.checked ≥ cfg.maxCandidates then break
  return finish cfg p s

/-- Preserve the existing source-checking compiler API. The graph-native
optimizer then works against its selected exact graph. -/
def compile (inputs : Nat) (es : List Expr) (atlas : Option GraphAtlas := none)
    (cfg : SearchConfig := {}) : Except String GraphPlan := do
  let p ← compileBest inputs es
  optimize p.graph atlas cfg

end GraphSearch
end AxiomAD
