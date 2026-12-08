import FloatFormatCertificate

open AxiomADResearch.FloatFormatCertificate

/-- The probe is limited to finite operands. The proven local bound checker
    accepts finite arithmetic or cast results and rejects exceptional ones.
    Square root is checked independently by the Python midpoint oracle. -/
inductive Outcome where | accepted | exceptional | sqrtOnly

def parseFormat : String → Option Format
  | "32" => some .binary32
  | "64" => some .binary64
  | _ => none

def parseOp : String → Option Op
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul
  | "div" => some .div | "fma" => some .fma | _ => none

def require (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

def checkLine (line : String) : IO Outcome := do
  let [bs, opname, sa, sb, sc, so] := line.splitOn ","
    | throw (IO.userError s!"Malformed row: {line}")
  let some f := parseFormat bs | throw (IO.userError "Unsupported format")
  let some a := sa.toNat? | throw (IO.userError "Invalid operand a")
  let some b := sb.toNat? | throw (IO.userError "Invalid operand b")
  let some c := sc.toNat? | throw (IO.userError "Invalid operand c")
  let some out := so.toNat? | throw (IO.userError "Invalid output")
  let some x := decodeWord f a | throw (IO.userError "Nonfinite or invalid operand a")
  let some y := decodeWord f b | throw (IO.userError "Nonfinite or invalid operand b")
  let some z := decodeWord f c | throw (IO.userError "Nonfinite or invalid operand c")
  if opname == "sqrt" then
    require (out < wordCount f) "Invalid sqrt word"
    return .sqrtOnly
  if opname == "cast32" || opname == "cast64" then
    let dst := if opname == "cast32" then Format.binary32 else Format.binary64
    require (dst != f && out < wordCount dst) "Invalid cast"
    if (decodeWord dst out).isSome then
      require (checkCast f dst a out) s!"Rejected finite cast: {line}"
      return .accepted
    else
      require (!checkCast f dst a out) "Exceptional cast admitted"
      return .exceptional
  let some op := parseOp opname | throw (IO.userError "Unsupported operation")
  require (out < wordCount f) "Invalid arithmetic word"
  if (decodeWord f out).isSome && (reference op x y z).isSome then
    require (check f op a b c out) s!"Rejected finite arithmetic result: {line}"
    return .accepted
  else
    require (!check f op a b c out) "Exceptional arithmetic result admitted"
    return .exceptional

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "Usage: lean --run CheckFloatTrace.lean TRACE.csv")
  let header :: lines := (← IO.FS.readFile path).splitOn "\n" | throw (IO.userError "Empty trace")
  require (header.trimAscii.toString == "bits,op,a,b,c,out") "Unexpected header"
  let mut accepted := 0
  let mut exceptional := 0
  let mut sqrtOnly := 0
  for raw in lines do
    let line := raw.trimAscii.toString
    unless line.isEmpty do
      match ← checkLine line with
      | .accepted => accepted := accepted + 1
      | .exceptional => exceptional := exceptional + 1
      | .sqrtOnly => sqrtOnly := sqrtOnly + 1
  require (accepted > 0) "No finite arithmetic or cast results"
  IO.println s!"PASS accepted={accepted} exceptional_rejected={exceptional} sqrt_python_only={sqrtOnly} total={accepted+exceptional+sqrtOnly}"
  return 0
