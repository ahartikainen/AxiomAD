import AxiomAD.Certificate
import Std.Data.HashMap

/-! Untrusted graph construction/editing. All optimizer results are checked by
PolyGraph.equivalent before selection. No expansion into expression trees. -/
namespace AxiomAD

structure GraphBuilder where
  inputCount : Nat
  code : Array Instr := #[]
  table : Std.HashMap Op Nat := {}

namespace GraphBuilder

def canonicalOp : Op → Op
  | .add a b => .add (min a b) (max a b)
  | .mul a b => .mul (min a b) (max a b)
  | op => op

def emit (b : GraphBuilder) (raw : Op) : Nat × GraphBuilder :=
  let op := canonicalOp raw
  match b.table[op]? with
  | some i => (i,b)
  | none =>
    let i := b.inputCount+b.code.size
    (i,{b with code := b.code.push ⟨i,op⟩,table := b.table.insert op i})

def finish (b : GraphBuilder) (outputs : Array Nat) : Graph := ⟨b.inputCount,b.code,outputs⟩

def remap (f : Nat → Nat) : Op → Op
  | .lit c => .lit c
  | .add a b => .add (f a) (f b)
  | .mul a b => .mul (f a) (f b)
  | .neg a => .neg (f a)

def inlineGraph (b : GraphBuilder) (g : Graph) (inputs : Array Nat) : Array Nat × GraphBuilder := Id.run do
  let mut builder := b
  let mut regs := inputs
  for i in g.instructions do
    let (j,next) := builder.emit (remap (fun k => regs.getD k 0) i.op)
    builder := next
    regs := regs.push j
  return (g.outputs.map (fun k => regs.getD k 0),builder)

/-- Pairwise balanced reduction, with a work-preserving tree and logarithmic
arithmetic depth. Empty sum is represented by the shared zero literal. -/
def balancedSum (b : GraphBuilder) (xs : Array Nat) : Nat × GraphBuilder := Id.run do
  if xs.isEmpty then return b.emit (.lit 0)
  let mut regs := xs
  let mut builder := b
  for _ in [:xs.size] do
    if regs.size ≤ 1 then break
    let mut next := #[]
    for i in [:((regs.size+1)/2)] do
      let a := regs[2*i]!
      if 2*i+1 < regs.size then
        let (j,b') := builder.emit (.add a regs[2*i+1]!)
        builder := b'
        next := next.push j
      else next := next.push a
    regs := next
  return (regs[0]!,builder)

def emitTerm (b : GraphBuilder) (m : Monomial) (c : Int) : Nat × GraphBuilder := Id.run do
  if m.isEmpty || c = 0 then return b.emit (.lit c)
  let mut builder := b
  let mut reg := m.head!
  for i in m.drop 1 do
    let (j,b') := builder.emit (.mul reg i)
    builder := b'
    reg := j
  if c = 1 then return (reg,builder)
  if c = -1 then return builder.emit (.neg reg)
  let (k,b') := builder.emit (.lit c)
  return b'.emit (.mul reg k)

def emitPolynomial (b : GraphBuilder) (p : Polynomial) : Nat × GraphBuilder := Id.run do
  let mut builder := b
  let mut regs := #[]
  for (m,c) in p do
    let (j,b') := builder.emitTerm m c
    builder := b'
    regs := regs.push j
  return builder.balancedSum regs

end GraphBuilder

namespace GraphEdit

def liveRegisters (g : Graph) : Array Bool := Id.run do
  let mut live := Array.replicate g.registerCount false
  for k in g.outputs do live := live.set! k true
  for i in g.instructions.toList.reverse do
    if live.getD i.target false then
      for k in i.op.inputs do live := live.set! k true
  return live

/-- Remove dead nodes and rebuild shared SSA. Invalid input is rejected. -/
def prune (g : Graph) : Option Graph := Id.run do
  if !g.valid then return none
  let live := liveRegisters g
  let mut b : GraphBuilder := {inputCount := g.inputCount}
  let mut regs := (List.range g.inputCount).toArray
  for i in g.instructions do
    if live.getD i.target false then
      let (j,b') := b.emit (GraphBuilder.remap (fun k => regs.getD k 0) i.op)
      b := b'
      regs := regs.push j
    else regs := regs.push 0
  return some (b.finish (g.outputs.map (fun k => regs.getD k 0)))

structure Cut where
  root : Nat
  boundary : Array Nat
  graph : Graph
  deriving Repr

/-- Extract a bounded contiguous topological window ending at root, then take
its live dependency cone. Boundary registers are formal inputs, in ascending
order. The cut may overlap other live outputs. -/
def cut (g : Graph) (root width : Nat) : Option Cut := Id.run do
  if root < g.inputCount || root ≥ g.registerCount || width = 0 || !g.valid then return none
  let endIdx := root-g.inputCount+1
  let code := g.instructions.extract (endIdx-width) endIdx
  let mut needed : List Nat := [root]
  let mut kept : List Instr := []
  for i in code.toList.reverse do
    if needed.contains i.target then
      kept := i :: kept
      needed := (needed.filter (· != i.target)) ++ i.op.inputs
  let boundary := (needed.eraseDups.mergeSort (· ≤ ·)).toArray
  let mut mapping := boundary.toList
  let mut result := #[]
  for i in kept do
    let op := GraphBuilder.remap (fun k => mapping.idxOf k) i.op
    result := result.push ⟨mapping.length,op⟩
    mapping := mapping ++ [i.target]
  let sub : Graph := ⟨boundary.size,result,#[mapping.idxOf root]⟩
  if sub.valid then return some ⟨root,boundary,sub⟩ else return none

/-- Replace a root with any compatible single-output subgraph. Preserve other
uses of the original region, then prune only globally dead instructions. The
caller must validate equivalence (not just reachability). -/
def replace (g : Graph) (c : Cut) (replacement : Graph) : Option Graph := Id.run do
  if !g.valid || !replacement.valid || replacement.outputs.size != 1 ||
      replacement.inputCount != c.boundary.size || c.root < g.inputCount ||
      c.root ≥ g.registerCount || !c.boundary.all (· < c.root) then return none
  let mut b : GraphBuilder := {inputCount := g.inputCount}
  let mut regs := (List.range g.inputCount).toArray
  for i in g.instructions do
    if i.target == c.root then
      let (os,b') := b.inlineGraph replacement (c.boundary.map (fun k => regs.getD k 0))
      b := b'
      regs := regs.push os[0]!
    else
      let (j,b') := b.emit (GraphBuilder.remap (fun k => regs.getD k 0) i.op)
      b := b'
      regs := regs.push j
  return prune (b.finish (g.outputs.map (fun k => regs.getD k 0)))

end GraphEdit

structure GraphMetrics where
  operations : Nat
  edges : Nat
  depth : Nat
  registers : Nat
  deriving Repr, DecidableEq, BEq, Hashable, Lean.ToJson, Lean.FromJson

namespace GraphMetrics

def ofGraph (g : Graph) : GraphMetrics := Id.run do
  let mut depth := Array.replicate g.inputCount 0
  let mut operations := 0
  let mut edges := 0
  for i in g.instructions do
    edges := edges+i.op.inputs.length
    match i.op with
    | .lit _ => depth := depth.push 0
    | _ =>
      operations := operations+1
      depth := depth.push (1+i.op.inputs.foldl (fun d j => max d (depth.getD j 0)) 0)
  return ⟨operations,edges,g.outputs.foldl (fun d j => max d (depth.getD j 0)) 0,g.registerCount⟩

def dominates (a b : GraphMetrics) : Bool :=
  a.operations ≤ b.operations && a.edges ≤ b.edges && a.depth ≤ b.depth && a.registers ≤ b.registers

/-- Cost weights are adjustable proxies, not wall-clock estimates. -/
structure Weights where
  operations : Nat := 4
  edges : Nat := 2
  depth : Nat := 1
  registers : Nat := 1
  deriving Repr

def cost (m : GraphMetrics) (w : Weights := {}) : Nat :=
  m.operations*w.operations + m.edges*w.edges + m.depth*w.depth + m.registers*w.registers

end GraphMetrics
end AxiomAD
