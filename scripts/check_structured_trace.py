#!/usr/bin/env python3
"""Validate actual V3 composed graph bit traces using the independent Lean fixture.

Set LEAN_PATH to the compiled research modules and Mathlib. The two graph
specifications are manually matched to the diagnostic wires, not verified parsing.
"""
import argparse
import csv
import pathlib
import subprocess
import tempfile

FIELDS = "model,path,sample,params,input,dparams,dinput,seed,dseed,value,jvp,gradient,hvp,input_gradient,input_hvp".split(",")
PATHS = {"scalar", "auto", "checkpoint1", "checkpoint3"}


def fixtures(path):
    with path.open(newline="", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        if reader.fieldnames != FIELDS:
            raise ValueError("unexpected trace schema")
        rows = list(reader)
    groups = set()
    source = ["module", "public import StructuredTraceFixture", "public meta import StructuredTraceFixture",
              "open AxiomADResearch.StructuredTraceFixture", "set_option maxRecDepth 8192",
              "set_option maxHeartbeats 0"]
    for i, row in enumerate(rows, 1):
        if set(row) != set(FIELDS) or row["model"] not in {"lower", "upper"}:
            raise ValueError(f"invalid row {i}")
        expected = PATHS | ({"gradient"} if row["model"] == "lower" else set())
        key = row["model"], row["path"], row["sample"]
        if row["path"] not in expected or row["sample"] not in {"0", "1", "2"} or key in groups:
            raise ValueError(f"invalid or duplicate row {i}")
        groups.add(key)
        args = []
        for name in FIELDS[3:]:
            vals = row[name].split(";") if row[name] else []
            if any(not v or not v.isascii() or not v.isdecimal() or int(v) >= 2**64 for v in vals):
                raise ValueError(f"invalid binary64 word in row {i}")
            args.append("[" + ",".join(vals) + "]")
        expr = f"checkRow {str(row['model']=='upper').lower()} {str(row['path']=='gradient').lower()} " + " ".join(args)
        source.append(f'#eval show IO Unit from do\n  unless {expr} do\n    throw (IO.userError "trace {i}: {key}")\n  IO.println "PASS trace {i} {row["model"]}/{row["path"]}"')
    required = {(m,p,str(i)) for m in ("lower","upper") for p in
                PATHS | ({"gradient"} if m == "lower" else set()) for i in range(3)}
    if groups != required:
        raise ValueError("incomplete trace coverage")
    # Exercise rejection with deliberately changed native value, JVP, gradient,
    # HVP and a nonfinite parameter. These use the same actual trace input.
    row = rows[0]
    for name in ("value", "jvp", "gradient", "hvp", "input_gradient", "input_hvp", "params"):
        bad = dict(row)
        v = bad[name].split(";")
        v[0] = "9218868437227405312" if name == "params" else "0"
        bad[name] = ";".join(v)
        args = ["[" + bad[k].replace(";", ",") + "]" for k in FIELDS[3:]]
        source.append('#eval show IO Unit from do\n  if checkRow false false ' + " ".join(args) +
                      f' then throw (IO.userError "accepted mutation {name}")\n  IO.println "PASS rejection {name}"')
    return "\n".join(source) + "\n", len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=pathlib.Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--emit", type=pathlib.Path)
    args = parser.parse_args()
    source, n = fixtures(args.trace)
    if args.emit:
        args.emit.write_text(source, encoding="utf-8")
    with tempfile.TemporaryDirectory() as tmp:
        file = pathlib.Path(tmp) / "StructuredTraceFixtures.lean"
        file.write_text(source, encoding="utf-8")
        subprocess.run([args.lean, "-DwarningAsError=true", "-j", "1", str(file)], check=True)
    print(f"PASS {n} actual composed graph traces and 7 mutation checks")


if __name__ == "__main__":
    main()
