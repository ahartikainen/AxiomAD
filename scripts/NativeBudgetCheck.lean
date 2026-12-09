import NativeTraceBinding
import Lean

/-! Executable JSON adapter for the checked arithmetic trace. Parsing and IO
are outside the formal contract; all arithmetic and bindings are rechecked by
the extracted checker and the exact-rational Lean checker. Word values are
JSON integers, never decimal floating-point numbers. -/
namespace AxiomADResearch.NativeBudgetCheck
open Lean Aeneas Aeneas.Std native_guards NativeArithmeticTrace NativeTraceBinding

structure Request where
  inputs : List Nat
  rows : List (List Nat)
  indices : List Nat
  words : List Nat
  outputs : List Nat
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

def checkRequest (r : Request) : Option (Array ℚ) := do
  let inputs ← r.inputs.mapM asWord >>= asSlice
  let words ← r.words.mapM asWord >>= asSlice
  let outputs ← r.outputs.mapM asWord >>= asSlice
  let rows ← r.rows.mapM asRow >>= asSlice
  let indices ← r.indices.mapM asIndex >>= asSlice
  match (certifyBoundBudget inputs rows indices words outputs).match with
  | .ok rs => rs
  | _ => none

def resultJson (r : Request) : Json :=
  match checkRequest r with
  | none => Json.mkObj [("accepted", toJson false)]
  | some rs => Json.mkObj [("accepted", toJson true),
      ("radii", Json.arr (rs.map fun q => Json.arr #[toJson (toString q.num), toJson (toString q.den)]))]

end AxiomADResearch.NativeBudgetCheck

open Lean AxiomADResearch.NativeBudgetCheck

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "Usage: lean --run NativeBudgetCheck.lean requests.json"; return 2
  let source ← IO.FS.readFile path
  match Json.parse source >>= (fromJson? : Json → Except String (List Request)) with
  | .error msg => IO.eprintln msg; return 2
  | .ok requests =>
    IO.println (Json.arr (requests.toArray.map resultJson)).compress
    return 0
