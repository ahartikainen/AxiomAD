import Tests.GraphAtlas
import AxiomAD

open AxiomAD

def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def expect [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit :=
  require (actual == expected) s!"{label}: expected {repr expected}, got {repr actual}"

def get (r : Except String α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def rejected (r : Except String α) : Bool :=
  match r with | .error _ => true | .ok _ => false

def x (i : Nat) : Expr := .input i

def shared : List Expr :=
  let t := Expr.mul (x 0) (x 1)
  [.add t t, .mul t t]

def testSharing : IO Unit := do
  let g ← get (compileChecked 2 shared)
  expect "three unique operations" g.graph.instructions.size 3
  let p := g.prepare
  expect "values" (← get (p.value (#[2,3] : Array Int))) #[12,36]
  expect "JVP" (← get (p.valueAndJvp (#[2,3] : Array Int) #[1,2])) (#[12,36], #[14,84])
  expect "weighted VJP" (← get (p.valueAndVjp (#[2,3] : Array Int) #[2,3])) (#[12,36], #[120,80])
  let decoded ← get (decode (encode g.graph))
  expect "roundtrip" decoded.graph g.graph
  expect "portable value" (← get (decoded.value (#[2,3] : Array Int))) #[12,36]
  require (rejected (p.value (#[2] : Array Int))) "input count"
  require (rejected (p.valueAndVjp (#[2,3] : Array Int) #[1])) "seed count"
  require (rejected (p.valueAndGrad (#[2,3] : Array Int))) "non-scalar gradient"
  require (rejected (certify g.graph [.lit 0, .lit 0])) "wrong source certificate"

def testRewrites : IO Unit := do
  let roots := ([0,3,4] : List Nat).map (fun i =>
    Expr.add (.mul (x i) (x 1)) (.mul (x i) (x 2)))
  let plain ← get (compileChecked 5 roots)
  let fast ← get (compileOptimized 5 roots)
  expect "unoptimized operations" plain.graph.instructions.size 9
  expect "created shared sum" fast.graph.instructions.size 4
  let best ← get (compileBest 5 roots)
  expect "select factored candidate" best.candidate .rewritten
  let values : Array Int := #[2,3,5,7,11]
  expect "factored values" (← get (fast.prepare.value values)) #[16,56,88]
  expect "factored VJP" (← get (fast.prepare.valueAndVjp values #[1,1,1]))
    (← get (plain.prepare.valueAndVjp values #[1,1,1]))
  let t := Expr.mul (x 0) (x 1)
  let bestDuplicate ← get (compileBest 2 [.add t t])
  expect "keep cheaper shared addition" bestDuplicate.candidate .original
  let cancelled := Expr.add (x 0) (.neg (x 0))
  expect "cancellation" cancelled.optimize (.lit 0)
  let bound := (Expr.add (.mul (x 0) (x 1)) (x 2)).specialize
    (fun i => if i = 0 then some 3 else if i = 1 then some 4 else none)
  expect "bound expression" bound (.add (.lit 12) (x 2))
  expect "bound degree" bound.degree 1
  expect "bound dependency" (bound.dependsOn 0) false
  let g ← get (compileChecked 3 [bound])
  expect "bound gradient" (← get (g.prepare.valueAndGrad (#[100,200,7] : Array Int))) (19,#[0,0,1])

def testCorners : IO Unit := do
  let p ← get (compileChecked 1 [.mul (x 0) (x 0)])
  expect "aliased operand" (← get (p.prepare.valueAndGrad (#[7] : Array Int))) (49,#[14])
  let dup ← get (compileChecked 1 [x 0,x 0])
  expect "duplicate output seed" (← get (dup.prepare.valueAndVjp (#[8] : Array Int) #[2,3])) (#[8,8],#[5])
  let c ← get (compileChecked 3 [.lit 5])
  expect "constant" (← get (c.prepare.valueAndGrad (#[1,2,3] : Array Int))) (5,#[0,0,0])
  let empty ← get (compileChecked 0 [.lit (-5)])
  expect "zero inputs" (← get (empty.prepare.valueAndGrad (#[] : Array Int))) (-5,#[])
  let noout ← get (compileChecked 1 [])
  expect "zero outputs" (← get (noout.prepare.valueAndVjp (#[9] : Array Int) #[])) (#[],#[0])
  require (rejected (compileChecked 1 [x 1])) "reject invalid input"
  let bad : Graph := ⟨1, #[⟨1,.add 1 0⟩], #[1]⟩
  require (rejected (prepare bad)) "reject forward reference"
  require (rejected (decode (encode bad))) "reject invalid serialized graph"
  require (rejected (prepare ⟨1,#[⟨0,.lit 4⟩],#[0]⟩)) "reject duplicate/input target"
  require (rejected (prepare ⟨1,#[],#[1]⟩)) "reject invalid output"
  require (rejected (decode "not JSON")) "reject malformed JSON"
  let unsupported := (Lean.toJson ({schemaVersion := 99, graph := dup.graph} : PortableProgram)).compress
  require (rejected (decode unsupported)) "reject unknown version"

def testHigherOrder : IO Unit := do
  let cubic := Expr.mul (.mul (x 0) (x 0)) (x 0)
  let coeff := cubic.taylor (fun _ => (2 : Int)) (fun _ => 3)
  expect "Taylor coefficients" coeff [8,36,54,27]
  expect "Taylor degree" cubic.degree 3
  let f := Expr.add (.mul (.mul (x 0) (x 0)) (x 1)) (.mul (.lit 3) (.mul (x 1) (x 1)))
  let grad ← get (compileOptimized 2 [f.deriveAt 0, f.deriveAt 1])
  expect "HVP via differentiated gradient" (← get (grad.prepare.valueAndJvp (#[2,3] : Array Int) #[1,-2]))
    (#[12,22],#[-2,-8])
  let direct ← get (compileChecked 2 [f])
  expect "matrix-free HVP" (← get (direct.prepare.valueGradHvp (#[2,3] : Array Int) #[1,-2]))
    (39,-32,#[12,22],#[-2,-8])
  require (rejected (direct.prepare.valueGradHvp (#[2,3] : Array Int) #[1])) "HVP direction count"
  let dup ← get (compileChecked 1 [Expr.mul (x 0) (x 0), Expr.mul (x 0) (x 0)])
  expect "fixed repeated output weights" (← get (dup.prepare.valueVjpHvp (#[2] : Array Int) #[3] #[2,-1]))
    (#[4,4],#[12,12],#[4],#[6])
  require (rejected (dup.prepare.valueGradHvp (#[2] : Array Int) #[3])) "HVP scalar output count"
  require (rejected (dup.prepare.valueVjpHvp (#[2] : Array Int) #[3] #[1])) "HVP seed count"
  let zero ← get (compileChecked 0 [.lit 7])
  expect "HVP no inputs" (← get (zero.prepare.valueGradHvp (#[] : Array Int) #[])) (7,0,#[],#[])
  let rat ← get (compileChecked 1 [.mul (x 0) (x 0)])
  expect "exact rational" (← get (rat.prepare.valueAndGrad (#[(3:Rat)/2]))) ((9:Rat)/4,#[(3:Rat)])
  expect "cubic family" f.family (.polynomial 3)
  expect "pairwise reformulation" (Moments.fastPairwise ([2,5,-1,7] : List Int))
    (Moments.pairwise ([2,5,-1,7] : List Int))
  for n in List.range 40 do
    let ys := (List.range n).map (fun i => Int.ofNat ((i*i+3*i+7)%31) - 15)
    expect "pairwise generated" (Moments.fastPairwise ys) (Moments.pairwise ys)

def next (s : Nat) : Nat := (1664525*s+1013904223)%4294967296

def generate (n : Nat) (seed : Nat) : Expr :=
  match n with
  | 0 => if seed%3 = 0 then .lit (Int.ofNat (seed%11)-5) else x (seed%4)
  | n+1 =>
    let a := generate n (next seed)
    let b := generate n (next (next seed + 17))
    match seed%5 with
    | 0 => .add a b
    | 1 => .mul a b
    | 2 => .neg a
    | 3 => .add a a
    | _ => .mul a a

def basis (j : Nat) : Env Int := fun i => if i = j then 1 else 0

def testGenerated : IO Unit := do
  for k in List.range 200 do
    let es := [generate (k%5+1) (next k), generate (k%4+1) (next (k+19))]
    let inputs : Array Int := #[-2,1,3,-1]
    let direction : Array Int := #[2,-1,1,4]
    let weights : Array Int := #[2,-3]
    let env : Env Int := fun i => inputs.getD i 0
    let dir : Env Int := fun i => direction.getD i 0
    let wantValue := (es.map (Expr.eval env)).toArray
    let wantJvp := (es.map (fun e => (Expr.jet env dir e).2)).toArray
    let wantVjp := (List.range 4 |>.map (fun i =>
      2 * (Expr.jet env (basis i) es[0]!).2 - 3 * (Expr.jet env (basis i) es[1]!).2)).toArray
    let wantHvp := (List.range 4 |>.map (fun i =>
      2 * (Expr.jet env dir (es[0]!.deriveAt i)).2 -
      3 * (Expr.jet env dir (es[1]!.deriveAt i)).2)).toArray
    let plain ← get (compileChecked 4 es)
    let fast ← get (compileOptimized 4 es)
    let best ← get (compileBest 4 es)
    require (graphCost best.graph ≤ graphCost plain.graph) "planner cost regression"
    let structurePlan ← get (GraphSearch.optimize plain.graph)
    for p in [plain.prepare, fast.prepare, best.prepare, structurePlan.prepare] do
      expect s!"generated value {k}" (← get (p.value inputs)) wantValue
      expect s!"generated JVP {k}" (← get (p.valueAndJvp inputs direction)) (wantValue,wantJvp)
      expect s!"generated VJP {k}" (← get (p.valueAndVjp inputs weights)) (wantValue,wantVjp)
      expect s!"generated HVP {k}" (← get (p.valueVjpHvp inputs direction weights))
        (wantValue,wantJvp,wantVjp,wantHvp)
    for e in es do
      let coeff := e.taylor env dir
      expect "generated Taylor linear coefficient" (Poly1.c1 coeff) (Expr.jet env dir e).2
      expect "generated Taylor exact evaluation" (Poly1.eval 2 coeff) (Expr.eval (fun i => env i+2*dir i) e)
      require (coeff.length ≤ e.degree+1) "degree bound"
      for j in List.range 4 do
        if !(e.dependsOn j) then expect "structural zero" (Expr.eval env (e.deriveAt j)) 0

def main : IO Unit := do
  testSharing
  IO.println "PASS shared graphs, JVP/VJP, certificates, serialization"
  testRewrites
  IO.println "PASS exact rewrites, created sharing, data specialization"
  testCorners
  IO.println "PASS aliasing, repeated seeds, zero sizes, malformed programs"
  testHigherOrder
  IO.println "PASS Taylor, symbolic and matrix-free Hessian-vector products, rationals, moments"
  testGenerated
  IO.println "PASS 200 generated two-output models, all four execution plans, exact oracle comparisons"

  AxiomAD.Tests.run
