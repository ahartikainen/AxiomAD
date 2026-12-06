import AxiomAD.Families
import AxiomAD.EliminationPlan

/-! A bounded offline superoptimizer for the exact polynomial fragment.
Enumeration is over SSA circuits (including shared intermediates), not only
expression trees. A signature is recomputed from each stored graph on import.
The search space is intentionally restricted and is not a minimal-circuit proof. -/
namespace AxiomAD

structure AtlasConfig where
  inputs : Nat := 2
  maxOps : Nat := 3
  maxCases : Nat := 10000
  literals : List Int := [-1,0,1,2]
  limits : PolyLimits := {}
  deriving Repr

structure GraphAtlas where
  inputCount : Nat
  buckets : Std.HashMap (List Polynomial) (List Graph) := {}
  examined : Nat := 0
  liveCases : Nat := 0
  certified : Nat := 0
  rejected : Nat := 0
  deriving Inhabited

namespace GraphAtlas

def insert (a : GraphAtlas) (l : PolyLimits) (g : Graph) : GraphAtlas :=
  if g.inputCount != a.inputCount || g.outputs.size != 1 then {a with rejected := a.rejected+1}
  else match PolyGraph.signature l g with
  | none => {a with rejected := a.rejected+1}
  | some sig =>
    let old := a.buckets.getD sig []
    let m := GraphMetrics.ofGraph g
    let updated := if old.any (fun h => (GraphMetrics.ofGraph h).dominates m) then old
      else g :: old.filter (fun h => !(m.dominates (GraphMetrics.ofGraph h)))
    {a with buckets := a.buckets.insert sig updated,certified := a.certified+1}

def size (a : GraphAtlas) : Nat := a.buckets.toList.foldl (fun n p => n+p.2.length) 0

def lookup (a : GraphAtlas) (l : PolyLimits) (g : Graph) : List Graph :=
  if g.inputCount != a.inputCount || g.outputs.size != 1 then [] else
    match PolyGraph.signature l g with
    | none => []
    | some sig => (a.buckets.getD sig []).filter (PolyGraph.equivalent l g)

/-- For add/mul use only one operand ordering. Repeated operands and arbitrary
previous registers are included. Literal and negation nodes count as nodes. -/
def ops (n : Nat) (lits : List Int) : List Op :=
  (lits.eraseDups.map Op.lit) ++ (List.range n).map Op.neg ++
  ((List.range n).flatMap (fun i => (List.range n).filter (i ≤ ·) |>.flatMap
    (fun j => [Op.add i j,Op.mul i j])))

def record (cfg : AtlasConfig) (a : GraphAtlas) (g : Graph) : GraphAtlas :=
  let a := {a with examined := a.examined+1}
  let live := GraphEdit.liveRegisters g
  if g.instructions.all (fun i => live.getD i.target false) then
    insert {a with liveCases := a.liveCases+1} cfg.limits g else a

/-- Depth-limited traversal. Every terminal candidate (including dead code) is
charged to the budget. The increasing-depth outer loop favors small circuits. -/
def enumerate (cfg : AtlasConfig) (code : Array Instr) (a : GraphAtlas) : Nat → GraphAtlas
  | 0 =>
    if a.examined ≥ cfg.maxCases || code.isEmpty then a else
      record cfg a ⟨cfg.inputs,code,#[cfg.inputs+code.size-1]⟩
  | depth+1 => Id.run do
    let mut result := a
    let next := cfg.inputs+code.size
    for op in ops next cfg.literals do
      if result.examined ≥ cfg.maxCases then break
      -- Identical prior operations can be represented by one shared register.
      if !(code.any (fun i => i.op == op)) then
        result := enumerate cfg (code.push ⟨next,op⟩) result depth
    return result

def build (cfg : AtlasConfig := {}) : Except String GraphAtlas := Id.run do
  if cfg.inputs > 6 || cfg.maxOps > 8 || cfg.maxCases = 0 || cfg.literals.length > 16 then
    return .error "Atlas bounds: <=6 inputs, <=8 instructions, <=16 literals, positive budget"
  let mut a : GraphAtlas := {inputCount := cfg.inputs}
  for i in [:cfg.inputs] do
    if a.examined ≥ cfg.maxCases then break
    a := record cfg a ⟨cfg.inputs,#[],#[i]⟩
  for k in [1:cfg.maxOps+1] do
    if a.examined ≥ cfg.maxCases then break
    a := enumerate cfg #[] a k
  return .ok a

/-- Portable atlas entries are candidate graphs, not trusted claims about
semantics or cost. Canonical signature and cost are recomputed when loaded. -/
structure Archive where
  schemaVersion : Nat := 1
  inputCount : Nat
  graphs : List Graph
  deriving Lean.ToJson, Lean.FromJson

def archive (a : GraphAtlas) : Archive :=
  {inputCount := a.inputCount, graphs := (a.buckets.toList.flatMap Prod.snd).mergeSort
    (fun g h => (Lean.toJson g).compress ≤ (Lean.toJson h).compress)}

def encode (a : GraphAtlas) : String := (Lean.toJson a.archive).compress

def decode (l : PolyLimits) (s : String) (maxEntries : Nat := 1000000) : Except String GraphAtlas := do
  let j ← Lean.Json.parse s
  let file ← (Lean.fromJson? j : Except String Archive)
  if file.schemaVersion != 1 || file.inputCount > 6 || file.graphs.length > maxEntries then
    throw "Unsupported atlas version, dimensions or entry budget"
  let mut a : GraphAtlas := {inputCount := file.inputCount}
  for g in file.graphs do
    let next := insert a l g
    if next.rejected != a.rejected then throw "Invalid or over-budget atlas entry"
    a := next
  return a

end GraphAtlas
end AxiomAD
