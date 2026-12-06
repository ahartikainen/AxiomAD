import AxiomAD
open AxiomAD

def get (r : Except String α) : IO α :=
  match r with | .ok a => pure a | .error e => throw (IO.userError e)

def main (args : List String) : IO Unit := do
  let b := Expr.input 1
  let c := Expr.input 2
  let roots := ([0,3,4] : List Nat).map (fun i =>
    Expr.add (.mul (.input i) b) (.mul (.input i) c))
  let raw ← get (compileChecked 5 roots)
  let best ← get (compileBest 5 roots)
  IO.println s!"AxiomAD 0.2.0; exact arithmetic; selected: {repr best.candidate}"
  IO.println s!"Raw operations: {raw.graph.instructions.size}; selected: {best.graph.instructions.size}"
  let (v,g) ← get (best.prepare.valueAndVjp (#[2,3,5,7,11] : Array Int) #[1,1,1])
  IO.println s!"values = {v}; weighted VJP = {g}"
  let encoded := encode best.graph
  IO.println s!"Portable program: {encoded}"
  if let some path := args.head? then
    IO.FS.writeFile path encoded
    IO.println s!"Wrote {path}"
