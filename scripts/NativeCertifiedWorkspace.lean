import NativeCertifiedGate
import NativeCertifiedText

/-! Trusted executable adapter for the audited canonical request/acceptance
core. Float arithmetic only PROPOSES a candidate; every word and every radius
is independently checked by `certifyPacket`. The pure decimal text codec is audited separately;
process transport remains a trusted boundary. This process accepts one bounded request and
never returns raw numerical values on rejection. -/
open Aeneas Aeneas.Std AxiomADResearch
open NativeCertifiedRequest NativeCertifiedGate NativeScalarSweepBudget NativeScalarGraphCompiler
open NativeCertifiedText

private def floatOfWord (w : U64) : Float := Float.ofBits (UInt64.ofNat w.val)

private def proposeWord (row : CodeRow) (xs : Array U64) : Option U64 := do
  let a := floatOfWord (← xs[row.a]?)
  let b := floatOfWord (← xs[row.b]?)
  let c := floatOfWord (← xs[row.c]?)
  let v ← match row.op with
    | 0 => some (-a)
    | 1 => some (a*a)
    | 2 => some (1/a)
    | 3 => some (a+b)
    | 4 => some (a-b)
    | 5 => some (a*b)
    | 6 => some (a/b)
    | 7 => some a.sqrt
    | 8 => some (a.fma b c)
    | _ => none
  asWord v.toBits.toNat

private def produce : Producer := fun p => do
  let program := compileSweep p.tape p.output
  let expected ← asSlice (prefixWords p.inputs p.directions)
  let rows ← program.1.mapM asRow >>= asSlice
  let indices ← program.2.mapM asIndex >>= asSlice
  let mut words := expected.val.toArray
  for row in program.1 do
    let w ← proposeWord row words
    words := words.push w
  let actual ← program.2.mapM (fun j => words[j]?) >>= asSlice
  let ws ← asSlice words.toList
  some ⟨expected,rows,indices,ws,actual⟩

/-- Use the production pure text codec; it refuses negative radii or
    an invalid radius count rather than rendering an ambiguous receipt. -/
private def response (r : Receipt) : Option String :=
  encodeReceipt r.echo r.radii

private def checkLine (line : String) : Except UInt32 String := do
  if line.utf8ByteSize > 8192 then throw 2
  let line := (line.dropEndWhile (· == '\n')).toString
  let some fields := parseLine line | throw 2
  let some receipt := certifyPacket fields produce | throw 3
  let some text := response receipt | throw 3
  return text

/-- The optional batch mode is solely for the test relay, which amortizes
    import cost in resource-constrained CI/development environments. The
    production adapter's one-request protocol is unchanged. -/
def main (args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  if args == ["--batch-test"] then
    let stdout ← IO.getStdout
    repeat
      let line ← stdin.getLine
      if line.isEmpty then return 0
      match checkLine line with
      | .ok r => stdout.putStrLn r
      | .error e => stdout.putStrLn ("AXIOMAD-REJECT-" ++ toString e)
      stdout.flush
  if !args.isEmpty then return 2
  let line ← stdin.getLine
  if line.utf8ByteSize > 8192 then return 2
  let extra ← stdin.getLine
  if !extra.isEmpty then return 2
  match checkLine line with
  | .error e => return e
  | .ok r => IO.println r; return 0
