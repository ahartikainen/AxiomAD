#!/usr/bin/env python3
"""Check real Rust bit traces using the compiled NativeUnaryAdmission Lean module.

Set LEAN_PATH to include the verified research modules and Mathlib first.
This is per-call validation, not a universal proof of Rust execution.
"""
import argparse
import csv
import pathlib
import subprocess
import tempfile

OPS = {"neg", "square", "exp", "log", "inv", "softplus", "sigmoid"}
FIELDS = "path,op,x,dx,seed,dseed,value,jvp,gradient,hvp".split(",")
PATHS = {"v2", "v3", "gradient"}
ONE = 4607182418800017408
ATOL = "(1/10^30)"
RTOL = "(1/10^12)"


def fixtures(path, interval=False):
    with path.open(newline="", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        if reader.fieldnames != FIELDS:
            raise ValueError("unexpected trace schema")
        rows = list(reader)
    if not rows:
        raise ValueError("empty trace")
    groups = {}
    result = ["module", "public import NativeUnaryAdmission", "public meta import NativeUnaryAdmission", "",
              "open AxiomADResearch.NativeUnaryAdmission", "set_option maxRecDepth 4096",
              "set_option maxHeartbeats 0", ""]
    for i, row in enumerate(rows, 1):
        if set(row) != set(FIELDS) or row["op"] not in OPS or row["path"] not in PATHS:
            raise ValueError(f"invalid row {i}")
        vals = [row[k] for k in FIELDS[2:]]
        if any(not v or not v.isascii() or not v.isdecimal() or int(v) >= 2**64 for v in vals):
            raise ValueError(f"invalid binary64 word in row {i}")
        x, dx, w, dw, y, j, g, h = map(int, vals)
        key = (row["op"], x)
        paths = groups.setdefault(key, set())
        if row["path"] in paths:
            raise ValueError(f"duplicate path in row {i}")
        paths.add(row["path"])
        op = "." + row["op"]
        if row["path"] == "gradient":
            if (dx, w, dw, j, h) != (0, ONE, 0, 0, 0):
                raise ValueError(f"invalid first-order trace in row {i}")
            expr = f"checkGradient {op} {x} {y} {g} 28 {ATOL} {RTOL}"
        else:
            expr = f"checkCall {op} ⟨{x},{dx},{w},{dw}⟩ ⟨{y},{j},{g},{h}⟩ 28 {ATOL} {RTOL}"
        result.append(f'#eval show IO Unit from do\n  unless {expr} do\n    throw (IO.userError "trace row {i}: {row["path"]}/{row["op"]}")\n  IO.println "PASS trace {i} {row["path"]}/{row["op"]}"')
    if {op for op, _ in groups} != OPS or any(p != PATHS for p in groups.values()):
        raise ValueError("trace must cover every operation in all three paths")
    result.append('''#eval show IO Unit from do
  let one : Nat := 4607182418800017408
  let two : Nat := 4611686018427387904
  let negOne : Nat := 13830554455654793216
  let inf : Nat := 9218868437227405312
  let nan : Nat := 9221120237041090560
  let c : Call Nat := ⟨one,one,one,0⟩
  let r : Result4 Nat := ⟨one,two,two,two⟩
  unless checkCall .square c r 28 0 0 &&
      !(checkCall .square c {r with value := two} 28 0 0) &&
      !(checkCall .square c {r with jvp := one} 28 0 0) &&
      !(checkCall .square c {r with gradient := one} 28 0 0) &&
      !(checkCall .square c {r with hvp := 0} 28 0 0) &&
      !(checkGradient .square one one one 28 0 0) &&
      !(checkGradient .square one inf two 28 1 1) &&
      !(checkGradient .square nan one two 28 1 1) &&
      !(checkGradient .log 0 0 0 28 1 1) &&
      !(checkGradient .log negOne 0 0 28 1 1) &&
      !(checkGradient .inv 9223372036854775808 0 0 28 1 1) &&
      !(checkGradient .square 18446744073709551616 one two 28 1 1) &&
      !(checkGradient .square one one two 65 1 1) &&
      !(checkGradient .square one one two 28 (-1) 1) do
    throw (IO.userError "admission mutation/domain fixtures")
  IO.println "PASS 14 admission positive/mutation/domain checks"''')
    source = "\n".join(result) + "\n"
    if interval:
        source = source.replace("import NativeUnaryAdmission", "import NativeIntervalUnary")
        source = source.replace("open AxiomADResearch.NativeUnaryAdmission", "open AxiomADResearch.NativeUnaryAdmission AxiomADResearch.NativeIntervalUnary")
        source = source.replace("checkCall ", "checkCallWide ").replace("checkGradient ", "checkGradientWide ")
    return source, len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=pathlib.Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--emit", type=pathlib.Path, help="also retain generated Lean fixture")
    parser.add_argument("--interval", action="store_true", help="use the interval-aware round-33 checker")
    args = parser.parse_args()
    source, n = fixtures(args.trace, args.interval)
    if args.emit:
        args.emit.write_text(source, encoding="utf-8")
    with tempfile.TemporaryDirectory() as tmp:
        file = pathlib.Path(tmp) / "NativeTraceFixtures.lean"
        file.write_text(source, encoding="utf-8")
        subprocess.run([args.lean, "-DwarningAsError=true", "-j", "1", str(file)], check=True)
    print(f"PASS {n} real native trace rows")


if __name__ == "__main__":
    main()
