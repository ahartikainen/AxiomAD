import AxiomAD
open AxiomAD

def get (r : Except String α) : IO α :=
  match r with | .ok a => pure a | .error e => throw (IO.userError e)

def sumExpr (xs : List Nat) : Expr :=
  match xs with
  | [] => .lit 0
  | i :: is => is.foldl (fun s j => .add s (.input j)) (.input i)

def makeModel (family : String) (n : Nat) : List Expr :=
  if family == "except-one" then (List.range n).map (fun i => sumExpr ((List.range n).filter (· != i)))
  else if family == "windows" then (List.range (n-n/2+1)).map (fun i => sumExpr ((List.range (n/2)).map (i+·)))
  else [sumExpr (List.range n)]

def timeEval (p : PreparedGraph) (n reps : Nat) : IO (Nat × Int) := do
  let x : Array Int := Array.replicate n 2
  let w : Array Int := Array.replicate p.graph.outputs.size 1
  let mut checksum : Int := 0
  let start ← IO.monoNanosNow
  for k in [:reps] do
    let (vs,ds) ← get (p.valueAndVjp (x.set! 0 (Int.ofNat (k%17)-8)) w)
    checksum := checksum + (vs.toList.sum) + (ds.toList.sum)
  let stop ← IO.monoNanosNow
  return ((stop-start)/reps,checksum)

def bench (family : String) (n reps : Nat) : IO Unit := do
  let raw ← get (compile n (makeModel family n))
  let p ← get (prepare raw)
  let start ← IO.monoNanosNow
  let best ← get (GraphSearch.optimize raw)
  let stop ← IO.monoNanosNow
  unless PolyGraph.equivalent {} raw best.selected.graph do throw (IO.userError "Benchmark certificate unavailable")
  let (t0,c0) ← timeEval p n reps
  let (t1,c1) ← timeEval best.prepare n reps
  unless c0 == c1 do throw (IO.userError "Benchmark checksum mismatch")
  let a := GraphMetrics.ofGraph raw
  let b := GraphMetrics.ofGraph best.selected.graph
  IO.println s!"{family},{n},{raw.outputs.size},{reps},{a.operations},{b.operations},{a.depth},{b.depth},{t0},{t1},{stop-start},{best.label},{c0}"

def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 32
  let reps := (args[1]?.bind String.toNat?).getD 100
  if n < 4 || n > 64 || reps = 0 then throw (IO.userError "Require 4 <= inputs <= 64 and positive repetitions")
  IO.println "family,inputs,outputs,reps,original_ops,optimized_ops,original_depth,optimized_depth,original_ns,optimized_ns,prepare_ns,selected,checksum"
  for family in ["except-one","windows","chain"] do bench family n reps
