import CompilerSchedule

namespace AxiomADResearch.CompilerPortable

open UnifiedDAG
open Staging (Coeff)
open CompilerDAG (SourceKernel)

/-- V2 is a data-only text interchange for the nonlinear research compiler.
The V1 production polynomial JSON format is not changed. -/
def limit : Nat := 1000000
def literalLimit : Nat := 9007199254740991

def nat (s : String) : Option Nat := do
  let n ← s.toNat?
  if n ≤ limit then some n else none

def unary (s : String) : Option CompilerScalar.Unary :=
  match s with
  | "neg" => some .neg | "square" => some .square | "exp" => some .exp
  | "log" => some .log | "inv" => some .inv | _ => none

/-- Checked postfix coefficients. Every address and denominator is validated
before construction. A malformed stack never produces a coefficient. -/
def coeffStep (d p : Nat) (stack : List (Coeff ℚ)) (s : String) : Option (List (Coeff ℚ)) := do
  match s.splitOn ":" with
  | ["l",a,b] =>
    let x ← a.toInt?
    let y ← b.toNat?
    if x.natAbs ≤ literalLimit && 0 < y && y ≤ literalLimit then
      pure (.lit ((x : ℚ)/(y : ℚ)) :: stack)
    else none
  | ["d",i] =>
    let j ← nat i
    if j < d then pure (.data j :: stack) else none
  | ["p",i] =>
    let j ← nat i
    if j < p then pure (.active j :: stack) else none
  | ["+"] => match stack with | b::a::rest => some (.add a b :: rest) | _ => none
  | ["*"] => match stack with | b::a::rest => some (.mul a b :: rest) | _ => none
  | ["~"] => match stack with | a::rest => some (.neg a :: rest) | _ => none
  | _ => none

def coeff (d p : Nat) (s : String) : Option (Coeff ℚ) := do
  let ts := s.splitOn ","
  if ts.length > 256 then none else
    match ← ts.foldlM (coeffStep d p) [] with
    | [a] => some a
    | _ => none

def encodeCoeff : Coeff ℚ → List String
  | .lit v => [s!"l:{v.num}:{v.den}"]
  | .data i => [s!"d:{i}"]
  | .active i => [s!"p:{i}"]
  | .add a b => encodeCoeff a ++ encodeCoeff b ++ ["+"]
  | .mul a b => encodeCoeff a ++ encodeCoeff b ++ ["*"]
  | .neg a => encodeCoeff a ++ ["~"]

/-- Every typed index into a validated rectangular coefficient buffer is in bounds, including the zero-width case (there are no column indices). -/
theorem matrix_index (a : List (Coeff ℚ)) (m n : Nat) (h : a.length = m*n)
    (i : Fin m) (j : Fin n) : i.val*n+j.val < a.length := by
  rw [h]
  calc
    i.val*n+j.val < i.val*n+n := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*n := by ring
    _ ≤ m*n := Nat.mul_le_mul_right n i.isLt

/-- A successful decode constructs an intrinsically shape-correct instruction.
Both output size and reference type are determined by the checked operands. -/
def instr (d p : Nat) (Γ : List Nat) (ts : List String) : Option (Sigma (Instr (SourceKernel ℚ) Γ)) := do
  match ts with
  | ["unary",r,u] =>
    let ⟨n,q⟩ ← CompilerCSE.refAt Γ (← nat r)
    let u ← unary u
    pure ⟨n,.apply (.unary u n) q⟩
  | ["sum",r] =>
    let ⟨n,q⟩ ← CompilerCSE.refAt Γ (← nat r)
    pure ⟨1,.apply (.sum n) q⟩
  | ["copy",r] =>
    let ⟨n,q⟩ ← CompilerCSE.refAt Γ (← nat r)
    pure ⟨n,.apply (.copy n) q⟩
  | ["add",r,s] =>
    let ⟨n,q⟩ ← CompilerCSE.refAt Γ (← nat r)
    let ⟨m,v⟩ ← CompilerCSE.refAt Γ (← nat s)
    if h : m = n then pure ⟨n,.add q (h ▸ v)⟩ else none
  | "mat"::r::m::n::cs =>
    let ⟨k,q⟩ ← CompilerCSE.refAt Γ (← nat r)
    let m ← nat m
    let n ← nat n
    if n = k && m*n ≤ limit && cs.length = m*n then
      let a ← cs.mapM (coeff d p)
      if h : a.length = m*k then
        let c : Fin m → Fin k → Coeff ℚ := fun i j => a[i.val*k+j.val]'(matrix_index a m k h i j)
        pure ⟨m,.apply (.matrix c) q⟩
      else none
    else none
  | _ => none

def program (d p : Nat) (Γ : List Nat) : List (List String) → Option (Sigma (CompilerDAG.Source ℚ Γ))
  | [["output",r]] => do
    let ⟨n,q⟩ ← CompilerCSE.refAt Γ (← nat r)
    pure ⟨n,.output q⟩
  | ts::rest => do
    let ⟨m,i⟩ ← instr d p Γ ts
    let ⟨n,q⟩ ← program d p (m::Γ) rest
    pure ⟨n,.bind i q⟩
  | [] => none

structure Loaded where
  dataCount : Nat
  paramCount : Nat
  shapes : List Nat
  outputSize : Nat
  source : CompilerDAG.Source ℚ shapes outputSize

/-- Tokens separated by single ASCII spaces; empty lines are ignored.
Reject unknown versions, trailing instructions, ragged matrices and invalid
references. Resource limits are per object; not a sandbox for hostile inputs. -/
def load (s : String) : Option Loaded := do
  let lines := (s.splitOn "\n").filter (· != "")
  if lines.length > 100002 then none else
    match lines with
    | "AXIOMAD 2"::header::rest =>
      match header.splitOn " " with
      | "inputs"::d::p::ss =>
        let d ← nat d
        let p ← nat p
        let shapes ← ss.mapM nat
        let ⟨n,q⟩ ← program d p shapes (rest.map (·.splitOn " "))
        pure ⟨d,p,shapes,n,q⟩
      | _ => none
    | _ => none

/-- The runtime input boundary checks all vector lengths before constructing
an environment with the dependent shape indices. -/
def loadEnv : (shapes : List Nat) → List (List α) → Option (Env α shapes)
  | [],[] => some .nil
  | n::rest,v::vs => do
    if h : v.length = n then
      let e ← loadEnv rest vs
      pure (.cons (Vector.ofFn fun j => v[j.val]'(h ▸ j.isLt)) e)
    else none
  | _,_ => none

structure PreparedWire where
  paramCount : Nat
  shapes : List Nat
  outputSize : Nat
  executable : CompilerSchedule.Executable ℚ shapes outputSize

def prepareWire (q : Loaded) (data : Array ℚ) : Option PreparedWire :=
  if data.size = q.dataCount then
    some ⟨q.paramCount,q.shapes,q.outputSize,
      CompilerSchedule.compile 4 1 1 (fun i => data[i]?.getD 0) q.source⟩
  else none

def evaluate (q : PreparedWire) (params : Array ℚ) (inputs : List (List ℚ)) : Option (List ℚ) := do
  if params.size != q.paramCount then none else
    let e ← loadEnv q.shapes inputs
    let v ← CompilerSchedule.value q.executable CompilerScalar.rational (fun i => params[i]?.getD 0) e
    pure v.toList

/-- Prove that the dynamic lookup of any existing typed register roundtrips,
including a reference used for the final output. -/
theorem output_roundtrip (r : Ref Γ n) (d p : Nat) (s : String) (h : nat s = some r.depth) :
    program d p Γ [["output",s]] = some ⟨n,Program.output r⟩ := by
  simp [program,h,CompilerCSE.ref_at_depth]

-- The exact same textual fixture is exercised by the Python and Rust V2 runtimes.
def fixture : String := "AXIOMAD 2\ninputs 1 2 2\nmat 0 2 2 p:0 d:0 d:0 p:1\nunary 0 square\nunary 1 square\nadd 0 1\nsum 0\noutput 0\n"

#eval do
  let some q := load fixture | throw (IO.userError "portable V2 decode")
  unless q.shapes == [2] && q.outputSize == 1 && q.dataCount == 1 && q.paramCount == 2 do
    throw (IO.userError "portable V2 metadata")
  let some prep := prepareWire q #[1] | throw (IO.userError "portable V2 preparation")
  unless evaluate prep #[2,3] [[1,2]] == some [130] && (evaluate prep #[2] [[1,2]]).isNone &&
      (evaluate prep #[2,3] [[1]]).isNone do throw (IO.userError "portable V2 checked execution")
  -- Dependent environment construction is validated at this boundary too.
  let bad := ["AXIOMAD 1\ninputs 0 0 1\noutput 0", "AXIOMAD 2\ninputs 0 0 1\nmat 0 1 1 p:0\noutput 0",
    "AXIOMAD 2\ninputs 0 0 1\nmat 0 1 1 l:1:0\noutput 0", "AXIOMAD 2\ninputs 0 0 1 2\nadd 0 1\noutput 0",
    "AXIOMAD 2\ninputs 0 0 1\nmat 0 2 1 l:1:1\noutput 0", "AXIOMAD 2\ninputs 0 0 1\noutput 1"]
  unless bad.all (fun s => (load s).isNone) do throw (IO.userError "portable malformed input accepted")
  IO.println "PASS portable V2 loader and invalid-shape/address fixtures"

end AxiomADResearch.CompilerPortable
