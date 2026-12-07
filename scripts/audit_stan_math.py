#!/usr/bin/env python3
"""Inventory a pinned CmdStan source tarball against the AxiomAD research registry.

This is a discovery audit, not a proof coverage claim: Stan headers include
internal helpers and RNGs; overloads, aliases, composition and mathematical
semantics cannot be inferred by filename equality. A registered case is only
an evidence pointer. MIR dispatch detection is syntactic, not a support test.
"""

import argparse
import ast
import csv
import hashlib
import json
from pathlib import Path
import re
import tarfile

ROOT = Path(__file__).resolve().parents[1]
HEADER = re.compile(r"/stan/math/(prim|rev|fwd|mix)/(fun|prob)/([^/]+)\.hpp$")
PROB = re.compile(r"_(lpdf|lpmf|cdf|lcdf|lccdf|rng)$")


def dispatch_names(path):
    tree = ast.parse(path.read_text(encoding="utf-8"))
    functions = [node for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)
                 and node.name == "expression"]
    if len(functions) != 1:
        raise ValueError("review MIR expression dispatcher before auditing")
    names = set()
    for node in ast.walk(functions[0]):
        if isinstance(node, ast.Compare) and isinstance(node.left, ast.Name) and node.left.id == "name":
            for cmp in node.comparators:
                if isinstance(cmp, ast.Constant) and isinstance(cmp.value, str):
                    names.add(cmp.value)
                elif isinstance(cmp, (ast.Tuple, ast.List, ast.Set)):
                    names.update(x.value for x in cmp.elts if isinstance(x, ast.Constant) and isinstance(x.value, str))
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Dict) and any(
                isinstance(x, ast.Name) and x.id == "u" for x in node.targets):
            names.update(x.value for x in node.value.keys if isinstance(x, ast.Constant) and isinstance(x.value, str))
    return names


def write_csv(path, rows):
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="pinned cmdstan source .tar.gz")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    registry = json.loads((ROOT / "research/mathlib/cases.json").read_text(encoding="utf-8"))["cases"]
    evidence = {}
    for case in registry:
        for op in case["operations"]:
            evidence.setdefault(op, []).append(case["id"])
    dispatch = dispatch_names(ROOT / "research/runtime/stan_mir.py")
    layers = {}
    with tarfile.open(args.archive) as source:
        for member in source:
            match = HEADER.search(member.name)
            if member.isfile() and match:
                layer, family, name = match.groups()
                layers.setdefault((family, name), set()).add(layer)
    rows = []
    for (family, name), present in sorted(layers.items()):
        if "prim" not in present:
            continue
        suffix = PROB.search(name) if family == "prob" else None
        category = suffix.group(1) if suffix else ("function_header" if family == "fun" else "probability_helper_or_alias")
        rows.append({"name": name, "family": family, "category": category,
                     **{f"stan_{layer}_header": int(layer in present) for layer in ("prim", "rev", "fwd", "mix")},
                     "axiomad_exact_name_cases": len(evidence.get(name, [])),
                     "case_ids": ";".join(evidence.get(name, [])),
                     "explicit_mir_dispatch": int(name in dispatch),
                     "review_status": "research_evidence_only" if name in evidence else "no_exact_registry_name_review_required",
                     "end_to_end_verified": "not_established"})
    write_csv(args.output / "stan_math_inventory.csv", rows)
    corpus = list(csv.DictReader((ROOT / "research/mathlib/corpus_operations.csv").open(encoding="utf-8")))
    corpus_rows = []
    for op in corpus:
        name = op["operation"]
        corpus_rows.append({**op, "registered_cases": len(evidence.get(name, [])),
                            "case_ids": ";".join(evidence.get(name, [])),
                            "explicit_mir_dispatch": int(name in dispatch),
                            "mathematical_coverage": "case_scopes_require_review",
                            "numeric_coverage": "not_established_for_every_overload",
                            "native_refinement": "not_established", "full_verification": "not_established"})
    write_csv(args.output / "corpus_verification.csv", corpus_rows)
    def counts(group):
        return {"headers": len(group),
                "exact_registry_name": sum(row["axiomad_exact_name_cases"] > 0 for row in group),
                "explicit_mir_dispatch": sum(row["explicit_mir_dispatch"] for row in group)}
    fun = [r for r in rows if r["family"] == "fun"]
    prob = [r for r in rows if r["family"] == "prob" and r["category"] != "probability_helper_or_alias"]
    with args.archive.open("rb") as handle:
        source_hash = hashlib.file_digest(handle, "sha256").hexdigest()
    summary = {"source_archive": args.archive.name,
               "source_sha256": source_hash,
               "registry_cases": len(registry), "registry_statements": sum(len(c["theorems"]) for c in registry),
               "prim_function_headers": counts(fun), "canonical_suffix_probability_headers": counts(prob),
               "probability_by_suffix": {s: counts([r for r in prob if r["category"] == s]) for s in ("lpdf", "lpmf", "cdf", "lcdf", "lccdf", "rng")},
               "corpus_operations": len(corpus_rows),
               "corpus_with_registered_evidence": sum(row["registered_cases"] > 0 for row in corpus_rows),
               "corpus_explicit_mir_dispatch": sum(row["explicit_mir_dispatch"] for row in corpus_rows),
               "mir_dispatch_names": sorted(dispatch),
               "limitations": "Header names and registry associations are discovery proxies, not public API, overload, executable or proof coverage; MIR dispatch does not imply support for all shapes/modes."}
    (args.output / "stan_gap_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
