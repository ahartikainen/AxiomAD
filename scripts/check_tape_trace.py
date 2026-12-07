#!/usr/bin/env python3
"""Check every slot of the manually matched x, x*x, x*x+x prefix experiment.

The Rust example separately evaluates each prefix. This is not a trusted
extraction of intermediate states from the production executor.
"""
import argparse
import csv
from pathlib import Path
import subprocess
import tempfile

FIELDS = "sample,slot,x,dx,seed,dseed,value,jvp,gradient,hvp".split(",")


def fixtures(path):
    with path.open(newline="", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        if reader.fieldnames != FIELDS:
            raise ValueError("unexpected trace schema")
        rows = list(reader)
    groups = {}
    for row in rows:
        if set(row) != set(FIELDS) or any(v is None or not v.isascii() or not v.isdecimal() or
                                         int(v) >= 2**64 for v in row.values()):
            raise ValueError("invalid trace word")
        sample, slot = int(row["sample"]), int(row["slot"])
        if sample not in range(3) or slot not in range(3) or slot in groups.setdefault(sample, {}):
            raise ValueError("unexpected or duplicate trace slot")
        groups[sample][slot] = row
    if set(groups) != set(range(3)) or any(set(g) != set(range(3)) for g in groups.values()):
        raise ValueError("incomplete prefix trace")
    source = ["module", "public import NativeTapeReference", "public meta import NativeTapeReference",
              "open AxiomADResearch.NativeTapeReference AxiomADResearch.NativeUnaryAdmission",
              "set_option maxHeartbeats 0", "set_option maxRecDepth 8192",
              "def wire : List WireOp := [.unary .square 0,.add 1 0]",
              "def check (x dx u du : Nat) (cs : List Claim) : Bool := Id.run do",
              "  match decodeWord x,decodeWord dx,decodeWord u,decodeWord du,decodeTape 1 wire with",
              "  | some a,some b,some c,some d,some t =>",
              "    return admitCompleteTrace t (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => d) 16 0 0 cs",
              "  | _,_,_,_,_ => return false"]
    for sample, slots in sorted(groups.items()):
        row = slots[0]
        key = tuple(row[k] for k in FIELDS[2:6])
        if any(tuple(r[k] for k in FIELDS[2:6]) != key for r in slots.values()):
            raise ValueError("inconsistent input words within a trace")
        claims = [f"⟨{i},⟨" + ",".join(slots[i][k] for k in FIELDS[6:]) + "⟩⟩" for i in range(3)]
        args = " ".join(key)
        joined = "[" + ",".join(claims) + "]"
        source += [f'#eval show IO Unit from do\n  unless check {args} {joined} do\n    throw (IO.userError "prefix trace {sample}")\n  IO.println "PASS complete native prefix trace {sample}"']
        if sample == 0:
            bad_claims = [claims[1:], [claims[0],claims[1],claims[1]], claims[::-1],
                          [claims[0],claims[1],"⟨3,⟨0,0,0,0⟩⟩"],
                          [claims[0],claims[1],"⟨2,⟨0,0,0,0⟩⟩"],
                          [claims[0],claims[1],"⟨2,⟨9218868437227405312,0,0,0⟩⟩"]]
            names = ["omission", "duplicate", "reordering", "out of range", "changed output", "infinity"]
            for bad, name in zip(bad_claims, names):
                source += [f'#eval show IO Unit from do\n  if check {args} [{",".join(bad)}] then\n    throw (IO.userError "accepted {name}")\n  IO.println "PASS reject {name}"']
    source += ["#eval show IO Unit from do",
               "  unless (decodeTape 1 [.copy 1]).isNone && (decodeTape 1 [.sum [0,1]]).isNone &&",
               "    (decodeTape 1 [.dot [(0,1)]]).isNone && (decodeTape 1 [.solveRow 0 0 [(0,1)]]).isNone &&",
               "    (decodeTape 1 [.constant 9218868437227405312]).isNone do",
               '    throw (IO.userError "wire guard")', '  IO.println "PASS 5 raw wire guards"']
    return "\n".join(source) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    text = fixtures(args.trace)
    if args.emit:
        args.emit.write_text(text, encoding="utf-8")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "TapeFixtures.lean"
        path.write_text(text, encoding="utf-8")
        subprocess.run([args.lean, "-DwarningAsError=true", "-j", "1", str(path)], check=True)


if __name__ == "__main__":
    main()
