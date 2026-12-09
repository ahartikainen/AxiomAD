import NativeOutputBudget
import Lean

/-! Reference JSON harness. Parsing and I/O are outside the theorem. The
verifier's normalized graph, inputs, direction and requested output must be
supplied independently of the untrusted candidate trace. This intentionally
small harness limits expression expansion; it is not the shaped V4 API. -/
namespace AxiomADResearch.NativeSweepBudgetCheck
open Lean Aeneas Aeneas.Std native_guards NativeArithmeticTrace NativeTraceBinding
  NativeScalarGraphReal NativeScalarGraphCompiler NativeScalarSweepBudget

structure GraphRequest where
  inputs : List Nat
  directions : List Nat
  graph : List (List Nat)
  output : Nat
  deriving FromJson

structure Candidate where
  expected : List Nat
  rows : List (List Nat)
  indices : List Nat
  words : List Nat
  actual : List Nat
  deriving FromJson

def asSlice {T : Type} (xs : List T) : Option (Slice T) :=
  if h : xs.length ≤ Usize.max then some (Slice.from xs h) else none

def asWord (n : Nat) : Option U64 :=
  if h : n < 2^UScalarTy.U64.numBits then some (U64.ofNatCore n h) else none

def asIndex (n : Nat) : Option Usize :=
  if h : n < 2^UScalarTy.Usize.numBits then some (Usize.ofNatCore n h) else none

def asOp (n : Nat) : Option U8 :=
  if h : n < 2^UScalarTy.U8.numBits then some (U8.ofNatCore n h) else none

def asRow : List Nat → Option ArithmeticTraceRow
  | [op,a,b,c] => do
    let op ← asOp op
    let a ← asIndex a
    let b ← asIndex b
    let c ← asIndex c
    pure ⟨op,a,b,c⟩
  | _ => none

def parseRow (n : Nat) : List Nat → Option (Row n)
  | [op,a,b,c] =>
    if ho : op < 9 then if ha : a < n then if hb : b < n then if hc : c < n then
      some ⟨⟨op,ho⟩,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    else none else none else none else none
  | _ => none

def parseTape (n : Nat) (rs : List (List Nat)) : Option (Sigma (Tape n)) :=
  match rs with
  | [] => some ⟨n,.done⟩
  | r::rest => do
    let row ← parseRow n r
    let tail ← parseTape (n+1) rest
    pure ⟨tail.1,.step row tail.2⟩

structure Parsed where
  k : Nat
  m : Nat
  tape : Tape k m
  output : Fin m
  inputs : Words
  directions : Words

def parse (r : GraphRequest) : Option Parsed := do
  let k := r.inputs.length
  -- The direct sweep avoids tree expansion; bounded harness resource limits.
  if k = 0 || k > 32 || r.graph.length > 128 || r.directions.length != k then none else
    let inputs ← r.inputs.mapM asWord >>= asSlice
    let directions ← r.directions.mapM asWord >>= asSlice
    let t ← parseTape k r.graph
    if h : r.output < t.1 then
      some ⟨k,t.1,t.2,⟨r.output,h⟩,inputs,directions⟩
    else none

def compiledJson (r : GraphRequest) : Json :=
  match parse r with
  | none => Json.mkObj [("accepted",toJson false)]
  | some p =>
    let c := compileSweep p.tape p.output
    Json.mkObj [("accepted",toJson true),
      ("expected",toJson ((prefixWords p.inputs p.directions).map (·.val))),
      ("rows",toJson (c.1.map fun r => [r.op,r.a,r.b,r.c])),
      ("indices",toJson c.2)]

def check (request : GraphRequest) (r : Candidate) : Option (Array ℚ) := do
  let p ← parse request
  let expected ← r.expected.mapM asWord >>= asSlice
  let rows ← r.rows.mapM asRow >>= asSlice
  let indices ← r.indices.mapM asIndex >>= asSlice
  let words ← r.words.mapM asWord >>= asSlice
  let actual ← r.actual.mapM asWord >>= asSlice
  match (certifySweepBudget p.tape p.output p.inputs p.directions expected rows indices words actual).match with
  | .ok rs => rs
  | _ => none

def checkedJson (request : GraphRequest) (r : Candidate) : Json :=
  match check request r with
  | none => Json.mkObj [("accepted",toJson false)]
  | some rs => Json.mkObj [("accepted",toJson true),
      ("radii",Json.arr (rs.map fun q => Json.arr #[toJson (toString q.num),toJson (toString q.den)]))]

end AxiomADResearch.NativeSweepBudgetCheck

/-! Independent shaped request / candidate interface. The requested public
shape, literal data, active lanes, direction and output are not taken from
the untrusted reference program or observed native output. -/
namespace AxiomADResearch.NativeShapedBudgetCheck
open Lean Aeneas Aeneas.Std native_guards NativeArithmeticTrace NativeTraceBinding
  NativeScalarGraphReal NativeScalarGraphCompiler NativeScalarSweepBudget NativeShapedNormalize
  NativeShapedTape NativeOutputBudget NativeSweepBudgetCheck

structure GroupSpec where
  shape : Nat -- 0 = scalar, 1 = vector (even at width one)
  words : List Nat
  active : Bool
  direction : List Nat
  deriving FromJson

structure ShapedRequest where
  inputs : List GroupSpec
  literals : List GroupSpec
  ops : List (List Nat)
  output : Nat
  toleranceNum : Nat
  toleranceDen : Nat
  deriving FromJson

structure ObservedCandidate where
  expected : List Nat
  rows : List (List Nat)
  indices : List Nat
  words : List Nat
  actual : List Nat
  observed : List Nat
  deriving FromJson

def GroupSpec.valid (g : GroupSpec) : Bool :=
  (g.shape == 0 && g.words.length == 1 || g.shape == 1 && g.words.length > 0) &&
  (if g.active then g.direction.length == g.words.length else g.direction.isEmpty)

def groupSlots (k start : Nat) (gs : List GroupSpec) : Option (List (NativeShapedNormalize.Group (Fin k))) :=
  match gs with
  | [] => some []
  | g::rest => do
    let lanes ← (List.range g.words.length).mapM fun j =>
      if h : start+j < k then some (⟨start+j,h⟩ : Fin k) else none
    let tail ← groupSlots k (start+g.words.length) rest
    return ⟨if g.shape == 0 then .scalar else .vector g.words.length,lanes⟩::tail

def parseOp : List Nat → Option Op
  | [0,a,0] => some (.literal a)
  | [1,a,b] => some (.binary .add a b)
  | [2,a,b] => some (.binary .sub a b)
  | [3,a,b] => some (.binary .mul a b)
  | [4,a,b] => some (.scale a b)
  | [5,a,0] => some (.sum a)
  | [6,a,0] => some (.special .neg a)
  | [7,a,0] => some (.special .square a)
  | [8,a,0] => some (.special .reciprocal a)
  | [9,a,0] => some (.special .divide a)
  | [10,a,0] => some (.special .sqrt a)
  | [11,a,0] => some (.special .fma a)
  | _ => none

def activeSlots (start : Nat) (gs : List GroupSpec) : List Nat :=
  match gs with
  | [] => []
  | g::rest => (if g.active then (List.range g.words.length).map (start+·) else []) ++ activeSlots (start+g.words.length) rest

structure ShapedParsed where
  k : Nat
  m : Nat
  request : Request k
  tape : Tape (k+3) m
  output : Fin m
  inputs : Words
  directions : Words
  coordinates : List (Coordinate k)
  tolerance : ℚ

def parseShaped (r : ShapedRequest) : Option ShapedParsed := do
  let groups := r.inputs ++ r.literals
  let flat := groups.flatMap (·.words)
  let k := flat.length
  if k == 0 || k > 24 || r.ops.length > 12 || r.toleranceDen == 0 ||
    !groups.all GroupSpec.valid || r.literals.any (·.active) then none else
    let ig ← groupSlots k 0 r.inputs
    let lg ← groupSlots k (r.inputs.flatMap (·.words)).length r.literals
    let ops ← r.ops.mapM parseOp
    let req : Request k := ⟨ig,lg,ops,r.output⟩
    let (rs,o) ← normalizedCode req
    if rs.length > 128 then none else
      let t ← parseTape (k+3) (rs.map fun v => [v.op,v.a,v.b,v.c])
      if h : o < t.1 then
        if tapeMatches req t.2 ⟨o,h⟩ then
          let constants := (List.ofFn constantWord).map (·.val)
          let inputs ← (flat ++ constants).mapM asWord >>= asSlice
          let ds := groups.flatMap fun g => if g.active then g.direction else List.replicate g.words.length 0
          let dirs ← (ds ++ [0,0,0]).mapM asWord >>= asSlice
          let active ← (activeSlots 0 r.inputs).mapM fun j => if hj : j < k then some (⟨j,hj⟩ : Fin k) else none
          let coordinates := [Coordinate.value] ++ active.map Coordinate.gradient ++ active.map Coordinate.hvp
          some ⟨k,t.1,req,t.2,⟨o,h⟩,inputs,dirs,coordinates,(r.toleranceNum : ℚ)/r.toleranceDen⟩
        else none
      else none

def compileShapedJson (r : ShapedRequest) : Json :=
  match parseShaped r with
  | none => Json.mkObj [("accepted",toJson false)]
  | some p =>
    let c := compileSweep p.tape p.output
    Json.mkObj [("accepted",toJson true),
      ("expected",toJson ((prefixWords p.inputs p.directions).map (·.val))),
      ("rows",toJson (c.1.map fun r => [r.op,r.a,r.b,r.c])),
      ("indices",toJson c.2),
      ("projection",toJson (p.coordinates.map Coordinate.index)),
      ("normalized",Json.mkObj [("inputs",toJson (p.inputs.val.map (·.val))),("directions",toJson (p.directions.val.map (·.val))),
        ("graph",toJson ((tapeCode p.tape).map fun r => [r.op,r.a,r.b,r.c])),("output",toJson p.output.val)])]

def checkShaped (request : ShapedRequest) (r : ObservedCandidate) : Option (List ℚ) := do
  let p ← parseShaped request
  let expected ← r.expected.mapM asWord >>= asSlice
  let rows ← r.rows.mapM asRow >>= asSlice
  let indices ← r.indices.mapM asIndex >>= asSlice
  let words ← r.words.mapM asWord >>= asSlice
  let actual ← r.actual.mapM asWord >>= asSlice
  let observed ← r.observed.mapM asWord
  match (certifyShapedBatch p.request p.tape p.output p.inputs p.directions expected rows indices words actual
    p.coordinates observed p.tolerance).match with
  | .ok rs => rs
  | _ => none

def checkedShapedJson (request : ShapedRequest) (r : ObservedCandidate) : Json :=
  match checkShaped request r with
  | none => Json.mkObj [("accepted",toJson false)]
  | some rs => Json.mkObj [("accepted",toJson true),
      ("radii",Json.arr ((rs.map fun q => Json.arr #[toJson (toString q.num),toJson (toString q.den)]).toArray))]

end AxiomADResearch.NativeShapedBudgetCheck


open Lean AxiomADResearch.NativeSweepBudgetCheck AxiomADResearch.NativeShapedBudgetCheck

def readJsonFile (path : String) : IO (Except String Json) := do
  return Json.parse (← IO.FS.readFile path)

def main (args : List String) : IO UInt32 := do
  let result ← match args with
    | ["compile-shaped",path] => do
      let requests ← readJsonFile path
      pure (requests >>= fun j => (fromJson? j : Except String (List ShapedRequest)).map (fun rs => rs.map compileShapedJson))
    | ["check-shaped",requestPath,candidatePath] => do
      let requests ← readJsonFile requestPath
      let candidates ← readJsonFile candidatePath
      pure (do
        let rs ← requests >>= fun j => (fromJson? j : Except String (List ShapedRequest))
        let cs ← candidates >>= fun j => (fromJson? j : Except String (List ObservedCandidate))
        if rs.length != cs.length then .error "Request/candidate length mismatch" else
          .ok (List.zipWith checkedShapedJson rs cs))
    | ["compile",path] => do
      let requests ← readJsonFile path
      pure (requests >>= fun j => (fromJson? j : Except String (List GraphRequest)).map (fun rs => rs.map compiledJson))
    | ["check",requestPath,candidatePath] => do
      let requests ← readJsonFile requestPath
      let candidates ← readJsonFile candidatePath
      pure (do
        let rs ← requests >>= fun j => (fromJson? j : Except String (List GraphRequest))
        let cs ← candidates >>= fun j => (fromJson? j : Except String (List Candidate))
        if rs.length != cs.length then .error "Request/candidate length mismatch" else
          .ok (List.zipWith checkedJson rs cs))
    | _ => pure (.error "Usage: compile or compile-shaped requests.json | check or check-shaped requests.json candidates.json")
  match result with
  | .error msg => IO.eprintln msg; return 2
  | .ok rs => IO.println (Json.arr rs.toArray).compress; return 0
