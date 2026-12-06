import AxiomAD
open AxiomAD

def main (args : List String) : IO Unit := do
  if args.length != 4 then
    throw (IO.userError "Usage: axiomad-atlas INPUTS MAX_OPS MAX_CASES OUTPUT.json")
  let some inputs := args[0]!.toNat? | throw (IO.userError "Invalid input count")
  let some maxOps := args[1]!.toNat? | throw (IO.userError "Invalid instruction limit")
  let some maxCases := args[2]!.toNat? | throw (IO.userError "Invalid case limit")
  let start ← IO.monoNanosNow
  let .ok a := GraphAtlas.build {inputs,maxOps,maxCases} | throw (IO.userError "Invalid atlas configuration")
  let stop ← IO.monoNanosNow
  let text := a.encode
  let .ok b := GraphAtlas.decode {} text | throw (IO.userError "Atlas failed independent re-indexing")
  unless b.buckets.size == a.buckets.size && b.size == a.size do
    throw (IO.userError "Atlas roundtrip mismatch")
  IO.FS.writeFile args[3]! text
  IO.println "inputs,max_ops,max_cases,examined,live,certified,rejected,classes,alternatives,bytes,build_ns"
  IO.println s!"{inputs},{maxOps},{maxCases},{a.examined},{a.liveCases},{a.certified},{a.rejected},{a.buckets.size},{a.size},{text.utf8ByteSize},{stop-start}"
