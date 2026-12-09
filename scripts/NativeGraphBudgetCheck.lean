import NativeScalarGraphCompiler
import Lean

/-! Reference JSON harness. Parsing and I/O are outside the theorem. The
verifier's normalized graph, inputs, direction and requested output must be
supplied independently of the untrusted candidate trace. This intentionally
small harness limits expression expansion; it is not the shaped V4 API. -/
namespace AxiomADResearch.NativeGraphBudgetCheck
open Lean Aeneas Aeneas.Std native_guards NativeArithmeticTrace NativeTraceBinding
  NativeScalarGraphReal NativeScalarGraphCompiler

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
  -- The prototype expands expression trees rather than sharing a DAG.
  if k = 0 || k > 8 || r.graph.length > 3 || r.directions.length != k then none else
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
    let c := compile p.tape p.output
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
  match (certifyGraphBudget p.tape p.output p.inputs p.directions expected rows indices words actual).match with
  | .ok rs => rs
  | _ => none

def checkedJson (request : GraphRequest) (r : Candidate) : Json :=
  match check request r with
  | none => Json.mkObj [("accepted",toJson false)]
  | some rs => Json.mkObj [("accepted",toJson true),
      ("radii",Json.arr (rs.map fun q => Json.arr #[toJson (toString q.num),toJson (toString q.den)]))]

end AxiomADResearch.NativeGraphBudgetCheck

open Lean AxiomADResearch.NativeGraphBudgetCheck

def readJsonFile (path : String) : IO (Except String Json) := do
  return Json.parse (← IO.FS.readFile path)

def main (args : List String) : IO UInt32 := do
  let result ← match args with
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
    | _ => pure (.error "Usage: lean --run NativeGraphBudgetCheck.lean compile requests.json | check requests.json candidates.json")
  match result with
  | .error msg => IO.eprintln msg; return 2
  | .ok rs => IO.println (Json.arr rs.toArray).compress; return 0
