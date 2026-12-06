import AxiomAD

namespace AxiomAD.Tests

def require (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

def expect [BEq A] [Repr A] (label : String) (actual expected : A) : IO Unit :=
  require (actual == expected) s!"{label}: expected {repr expected}, got {repr actual}"

def get (r : Except String A) : IO A :=
  match r with | .ok x => pure x | .error e => throw (IO.userError e)

def getSome (r : Option A) (message : String) : IO A :=
  match r with | some x => pure x | none => throw (IO.userError message)

def x := Expr.input

def sumExpr (xs : List Nat) : Expr :=
  match xs with
  | [] => .lit 0
  | i :: is => is.foldl (fun s j => .add s (x j)) (x i)

def compareGraphs (a b : Graph) (input : Array Int) : IO Unit := do
  require (PolyGraph.equivalent {} a b) "semantic certificate rejected"
  let pa ← get (prepare a)
  let pb ← get (prepare b)
  let direction := input.map (fun v => 2-v)
  let weights := (List.range a.outputs.size).toArray.map (fun i => Int.ofNat (i%5)-2)
  expect "value equivalence" (← get (pa.value input)) (← get (pb.value input))
  expect "JVP equivalence" (← get (pa.valueAndJvp input direction)) (← get (pb.valueAndJvp input direction))
  expect "VJP equivalence" (← get (pa.valueAndVjp input weights)) (← get (pb.valueAndVjp input weights))

def certificateTests : IO Unit := do
  let raw ← get (compile 3 [.add (.mul (x 0) (x 1)) (.mul (x 0) (x 2)),.mul (x 0) (x 1)])
  let factor ← get (compile 3 [.mul (x 0) (.add (x 1) (x 2)),.mul (x 0) (x 1)])
  compareGraphs raw factor #[2,-5,7]
  let wrong ← get (compile 3 [.mul (x 0) (.add (x 1) (.neg (x 2))),.mul (x 0) (x 1)])
  require (!(PolyGraph.equivalent {} raw wrong)) "reject wrong sign"
  let swapped := {factor with outputs := factor.outputs.reverse}
  require (!(PolyGraph.equivalent {} raw swapped)) "reject reordered outputs"
  let changed ← get (compile 4 [.mul (x 0) (.add (x 1) (x 2)),.mul (x 0) (x 1)])
  require (!(PolyGraph.equivalent {} raw changed)) "reject input ABI mismatch"
  let bad : Graph := ⟨1,#[⟨1,.add 1 0⟩],#[1]⟩
  require ((PolyGraph.signature {} bad).isNone) "reject cyclic graph"
  require ((PolyGraph.signature {maxTerms := 1} raw).isNone) "term budget"
  require ((PolyGraph.signature {maxProducts := 0} raw).isNone) "product budget"
  let squareChain : Graph := ⟨1,(List.range 12).toArray.map (fun i => ⟨i+1,.mul i i⟩),#[12]⟩
  require ((PolyGraph.signature {} squareChain).isNone) "degree budget prevents expanded squares"
  let fallback ← get (GraphSearch.optimize squareChain)
  expect "overbudget fallback" fallback.selected.graph squareChain
  -- A cut may share its predecessors with another requested output.
  let c ← getSome (GraphEdit.cut raw raw.outputs[0]! 3) "cut missing"
  expect "cut boundary" c.boundary #[0,1,2]
  let localFactor ← get (compile 3 [.mul (x 0) (.add (x 1) (x 2))])
  let edited ← getSome (GraphEdit.replace raw c localFactor) "edit missing"
  compareGraphs raw edited #[4,3,-8]
  let wrongLocal ← get (compile 3 [.lit 0])
  let mutant ← getSome (GraphEdit.replace raw c wrongLocal) "mutation construction"
  require (!(PolyGraph.equivalent {} raw mutant)) "reject incorrect local rewrite"
  -- No cancellation is inferred by comparing samples alone.
  let f ← get (compile 1 [.mul (x 0) (.add (x 0) (.lit (-1)))])
  let z ← get (compile 1 [.lit 0])
  require (!(PolyGraph.equivalent {} f z)) "reject equal-at-sample but unequal polynomial"

def familyTests : IO Unit := do
  let n := 16
  let raw ← get (compile n ((List.range n).map (fun i => sumExpr ((List.range n).filter (· != i)))))
  let p ← get (GraphSearch.optimize raw)
  compareGraphs raw p.selected.graph ((List.range n).toArray.map (fun i => Int.ofNat i-5))
  let old := GraphMetrics.ofGraph raw
  let new := GraphMetrics.ofGraph p.selected.graph
  require (new.operations < old.operations) "all-except-one should improve"
  IO.println s!"all-except-one: {old.operations} -> {new.operations} arithmetic ops; {p.label}"
  let windows ← get (compile 32 ((List.range 17).map (fun i => sumExpr ((List.range 16).map (i+·)))))
  let sig ← getSome (PolyGraph.signature {} windows) "window signature"
  let fast ← getSome (Families.prefixGraph 32 sig) "prefix recognizer"
  compareGraphs windows fast (Array.replicate 32 2)
  require ((GraphMetrics.ofGraph fast).operations < (GraphMetrics.ofGraph windows).operations) "prefix reuse"
  let winPlan ← get (GraphSearch.optimize windows)
  compareGraphs windows winPlan.selected.graph (Array.replicate 32 (-3))
  IO.println s!"overlapping windows: {(GraphMetrics.ofGraph windows).operations} -> {(GraphMetrics.ofGraph winPlan.selected.graph).operations} arithmetic ops; {winPlan.label}"
  let chain ← get (compile 32 [sumExpr (List.range 32)])
  let balanced ← get (GraphSearch.optimize chain)
  expect "balanced depth" (GraphMetrics.ofGraph balanced.selected.graph).depth 5
  compareGraphs chain balanced.selected.graph (Array.replicate 32 7)
  let scaled ← get (compile 8 ([2,3,5,7].map (fun c =>
    (List.range 8).foldl (fun s i => .add s (.mul (.lit c) (x i))) (.lit 0))))
  let sig ← getSome (PolyGraph.signature {} scaled) "scaled signature"
  let fast ← getSome (Families.scaledGraph 8 sig) "scaled recognizer"
  compareGraphs scaled fast (Array.replicate 8 3)
  require ((GraphMetrics.ofGraph fast).operations < (GraphMetrics.ofGraph scaled).operations) "scaled reuse"
  let unfactored ← get (compile 4 [.add (.mul (x 0) (x 1)) (.add (.mul (x 0) (x 2)) (.mul (x 0) (x 3)))])
  let sig ← getSome (PolyGraph.signature {} unfactored) "factor signature"
  let factored := Families.factoredGraph 4 sig
  compareGraphs unfactored factored #[3,4,5,6]
  expect "factor introduction count" (GraphMetrics.ofGraph factored).operations 3
  for n in List.range 40 do
    let ys := (List.range n).map (fun i => Int.ofNat ((i*i+5)%17)-8)
    let pre := Shared.prefixSums ys
    for i in [:n+1] do
      expect "except-one" (Shared.exceptSum ys i) (Shared.sum ys-ys.getD i 0)
      for j in [i:n+1] do
        expect "interval" (pre.getD j 0 - pre.getD i 0) (Shared.sum ((ys.drop i).take (j-i)))

def permutations (fuel : Nat) (xs : List Nat) : List (List Nat) :=
  match fuel with
  | 0 => if xs.isEmpty then [[]] else []
  | n+1 => if xs.isEmpty then [[]] else xs.flatMap (fun x =>
      (permutations n (xs.filter (· != x))).map (x::·))

def eliminationTests : IO Unit := do
  let g ← get (compile 3 [.mul (.add (x 0) (x 1)) (.add (x 1) (x 2)),.neg (.add (x 0) (x 1)),x 2])
  let p ← get (prepare g)
  let order := g.instructions.toList.map Instr.target
  let orders := permutations order.length order
  let actual ← getSome (EliminationPlan.plan g) "elimination plan"
  let mut best : Option EliminationPlan := none
  for os in orders do
    let candidate ← getSome (EliminationPlan.price g.structuralSystem os) "price"
    best := EliminationPlan.choose best (some candidate)
    let input : Env Int := fun i => (#[2,-4,7] : Array Int).getD i 0
    let r ← getSome (g.eliminateJacobian input os) "valid permutation rejected"
    let arr ← get (p.sparseJacobian (#[2,-4,7] : Array Int) os)
    expect "array sparse rows" arr.system.outputs r.system.outputs
    for i in [:3] do
      let v : Array Int := (List.range 3).toArray.map (fun j => if i = j then 1 else 0)
      let (_,jvp) ← get (p.valueAndJvp (#[2,-4,7] : Array Int) v)
      expect "arbitrary elimination vs JVP" (r.system.apply (fun j => v.getD j 0)).toArray jvp
  let exact ← getSome best "exhaustive search"
  expect "exact vs independent permutation search" actual.score exact.score
  require ((g.eliminateJacobian (fun _ => (1 : Int)) (order ++ order)).isNone) "duplicate order rejected"
  require ((g.eliminateJacobian (fun _ => (1 : Int)) []).isNone) "incomplete order rejected"
  IO.println s!"elimination orders checked: {orders.length}; best score {repr actual.score}"
  let edge ← get (compile 1 [.mul (x 0) (x 0),x 0,x 0,.lit 0])
  let ep ← getSome (EliminationPlan.plan edge) "edge plan"
  let r ← getSome (edge.eliminateJacobian (fun _ => (3 : Int)) ep.order) "edge elimination"
  expect "aliased inputs and outputs" (r.system.apply (fun _ => (2 : Int))) [12,2,2,0]
  let empty ← get (compile 0 [.lit 5])
  let r ← getSome (empty.eliminateJacobian (fun _ => (0 : Int)) [0]) "constant elimination"
  expect "constant derivative" (r.system.apply (fun _ => (0 : Int))) [0]

def atlasTests : IO Unit := do
  let a ← get (GraphAtlas.build {maxOps := 3,maxCases := 10000})
  require (a.examined > 100 && a.certified > 100 && a.size > 0) "atlas enumeration empty"
  let imported ← get (GraphAtlas.decode {} a.encode)
  expect "atlas reindexed classes" imported.buckets.size a.buckets.size
  expect "atlas reindexed alternatives" imported.size a.size
  let e ← get (compile 2 [.add (.mul (x 0) (x 1)) (.mul (x 0) (x 1))])
  let hits := imported.lookup {} e
  require (!hits.isEmpty) "atlas miss"
  for h in hits do compareGraphs e h #[3,7]
  let raw ← get (compile 3 [.add (.add (.mul (x 0) (x 1)) (.neg (.mul (x 0) (x 1)))) (x 2)])
  let c ← getSome (GraphEdit.cut raw (raw.outputs[0]!-1) 3) "atlas cut"
  require (c.boundary.size == 2) "unexpected boundary"
  let some h := (imported.lookup {} c.graph).head? | throw (IO.userError "local atlas miss")
  let edited ← getSome (GraphEdit.replace raw c h) "atlas replacement"
  compareGraphs raw edited #[2,5,9]
  let plan ← get (GraphSearch.optimize raw (some imported))
  compareGraphs raw plan.selected.graph #[2,5,9]
  require ((GraphMetrics.ofGraph plan.selected.graph).operations < (GraphMetrics.ofGraph raw).operations) "atlas planner improvement"
  let invalid := (Lean.toJson ({schemaVersion := 99,inputCount := 2,graphs := []} : GraphAtlas.Archive)).compress
  require ((GraphAtlas.decode {} invalid).isOk == false) "reject unknown atlas version"
  let invalidGraph : Graph := ⟨2,#[⟨2,.mul 2 0⟩],#[2]⟩
  let invalid := (Lean.toJson ({inputCount := 2,graphs := [invalidGraph]} : GraphAtlas.Archive)).compress
  require ((GraphAtlas.decode {} invalid).isOk == false) "reject malformed atlas graph"
  IO.println s!"atlas: {a.examined} examined, {a.liveCases} live, {a.certified} certified, {a.buckets.size} classes, {a.size} alternatives"

def run : IO Unit := do
  certificateTests
  IO.println "PASS graph-native exact certificates, mutations, resource limits, cut safety"
  familyTests
  IO.println "PASS shared residual, prefix, balanced and factored graph families"
  eliminationTests
  IO.println "PASS generalized elimination, exact search, arbitrary orders"
  atlasTests
  IO.println "PASS atlas enumeration, Pareto lookup, portable reload and substitution"

end AxiomAD.Tests
