import AxiomAD
open AxiomAD

def makeGraph (n : Nat) : Graph := Id.run do
  let mut code : Array Instr := #[⟨n,.lit 0⟩]
  let mut last := n
  for i in [:n] do
    let square := n+code.size
    code := code.push ⟨square,.mul i i⟩
    let total := n+code.size
    code := code.push ⟨total,.add last square⟩
    last := total
  return ⟨n,code,#[last]⟩

def get (r : Except String α) : IO α :=
  match r with | .ok a => pure a | .error e => throw (IO.userError e)

def bench (n reps : Nat) : IO Unit := do
  let p ← get (prepare (makeGraph n))
  let input : Array Int := Array.replicate n 2
  let (v,g) ← get (p.valueAndGrad input)
  unless v == Int.ofNat (4*n) && g.all (· == 4) do throw (IO.userError "benchmark oracle mismatch")
  let mut checksum : Int := 0
  let start ← IO.monoNanosNow
  for k in [:reps] do
    -- Vary the input: a pure constant evaluation could be hoisted out of the loop.
    let changed := input.set! 0 (Int.ofNat (k % 17) - 8)
    let (v,g) ← get (p.valueAndGrad changed)
    checksum := checksum + v + g.getD 0 0
  let stop ← IO.monoNanosNow
  IO.println s!"{n},{p.graph.instructions.size},{reps},{(stop-start)/(max 1 reps)},{checksum}"

def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 1000
  let reps := (args[1]?.bind String.toNat?).getD 50
  if n = 0 || reps = 0 then throw (IO.userError "positive n and repetitions required")
  IO.println "inputs,instructions,repetitions,ns_per_value_grad,checksum"
  bench n reps
  bench (4*n) reps
