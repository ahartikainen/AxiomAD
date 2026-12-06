import AxiomAD.Elimination

/-! Structural elimination planning. Unit nonzero weights model possible
edges; runtime values and cancellation do not influence this plan. Exact
search is deliberately restricted to small systems. -/
namespace AxiomAD

namespace Graph

def structuralSystem (g : Graph) : LinearSystem Int :=
  ⟨g.instructions.toList.map (fun i => ⟨i.target,Row.coalesce (i.op.inputs.map (fun j => (j,1)))⟩),
    g.outputs.toList.map (fun j => [(j,1)])⟩

end Graph

structure EliminationPlan where
  order : List Nat
  work : Nat
  peakTerms : Nat
  deriving Repr, DecidableEq, BEq

namespace EliminationPlan

def score (p : EliminationPlan) : Nat × Nat := (p.work,p.peakTerms)

def better (p q : EliminationPlan) : Bool :=
  p.work < q.work || (p.work == q.work && p.peakTerms < q.peakTerms)

def price (s : LinearSystem Int) (order : List Nat) : Option EliminationPlan := do
  let r ← s.run order
  if r.system.equations.isEmpty then some ⟨order,r.work,r.peakTerms⟩ else none

def choose (a b : Option EliminationPlan) : Option EliminationPlan :=
  match a,b with
  | none, _ => b
  | _, none => a
  | some p, some q => if better q p then b else a

/-- The selected next elimination is scored by local substitution work and
resulting fill. This is a heuristic, not a global optimality theorem. -/
def greedyOrder : Nat → LinearSystem Int → List Nat
  | 0, _ => []
  | fuel+1, s =>
    match s.equations with
    | [] => []
    | q :: qs =>
      let best := qs.foldl (fun a b =>
        let ca := (s.stepWork a,(s.eliminate a).terms)
        let cb := (s.stepWork b,(s.eliminate b).terms)
        if cb.1 < ca.1 || (cb.1 == ca.1 && cb.2 < ca.2) then b else a) q
      best.target :: greedyOrder fuel (s.eliminate best)

/-- Enumerate every remaining elimination choice, accumulating cost along
prefixes instead of re-evaluating all permutations from scratch. -/
def exactSearch : Nat → LinearSystem Int → Option EliminationPlan
  | 0, s => if s.equations.isEmpty then some ⟨[],0,s.terms⟩ else none
  | fuel+1, s =>
    if s.equations.isEmpty then some ⟨[],0,s.terms⟩ else
      s.equations.foldl (fun best q =>
        let candidate := (exactSearch fuel (s.eliminate q)).map (fun p =>
          ⟨q.target :: p.order,s.stepWork q + p.work,max s.terms p.peakTerms⟩)
        choose best candidate) none

/-- Always compare the topological and reverse-topological baselines. Exact
search is available only within the configured (hard capped) size limit. -/
def plan (g : Graph) (exactLimit : Nat := 7) : Option EliminationPlan := do
  if !g.valid then none else
    let s := g.structuralSystem
    let order := s.equations.map Local.target
    let baseline := choose (price s order) (price s order.reverse)
    let greedy := choose baseline (price s (greedyOrder order.length s))
    if order.length ≤ min exactLimit 8 then choose greedy (exactSearch order.length s) else greedy

end EliminationPlan
end AxiomAD
