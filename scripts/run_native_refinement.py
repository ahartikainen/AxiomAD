#!/usr/bin/env python3
"""Re-extract actual shared Rust guards and check their Lean refinement.

Uses the installed, pinned offline toolchains. Does not download dependencies
or reuse generated AxiomAD definitions from another invocation.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from run_mathlib_research import ROOT, ALLOW, load_cases
from run_research_audit import LEAN_COMMIT, MATHLIB_REV, digest, revision, run_dag, run_one

AENEAS_PIN = "nightly-2026.12.07-7d2dc39"
CHARON_PIN = "e24d723784bbaf54f33165d3b50ef1fe056de168"
NIGHTLY_DATE = "2026-11-25"
PROOFS = ROOT / "research/verification"
GUARDS = ROOT / "research/runtime/rust/src/native_guards.rs"
RESEARCH = ROOT / "research/mathlib"


def version(command, env):
    return subprocess.check_output(command, env=env, text=True, timeout=30).strip()


def module(filename, namespace, theorems, deps=()):
    return {"file": filename, "id": Path(filename).stem.lower(),
            "theorems": [namespace + "." + t for t in theorems],
            "dependencies": list(deps), "operations": []}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--aeneas", type=Path, required=True)
    parser.add_argument("--nightly", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=240)
    parser.add_argument("--v4-only", action="store_true",
                        help="Audit the integer/arena V4 refinement and its dependency closure only")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("timeout must be positive")
    mathlib, aeneas, nightly, output = (getattr(args, n).resolve() for n in
                                      ("mathlib", "aeneas", "nightly", "output"))
    output.mkdir(parents=True, exist_ok=True)
    source_dir = output / "sources"
    source_dir.mkdir(exist_ok=True)
    env = dict(os.environ)
    charon_env = dict(env, PATH=str(nightly / "bin") + os.pathsep + env["PATH"],
                      LD_LIBRARY_PATH=os.pathsep.join(filter(None, (str(nightly / "lib"), env.get("LD_LIBRARY_PATH")))),
                      CHARON_TOOLCHAIN_IS_IN_PATH="1", CARGO_NET_OFFLINE="true")
    versions = {"lean": version(["lean", "--version"], env),
                "aeneas": version([str(aeneas / "aeneas"), "-version"], env),
                "charon": version([str(aeneas / "charon"), "version"], charon_env),
                "nightly_rustc": version([str(nightly / "bin/rustc"), "--version"], charon_env)}
    if LEAN_COMMIT not in versions["lean"] or revision(mathlib) != MATHLIB_REV:
        parser.error("Unexpected Lean or Mathlib revision")
    if AENEAS_PIN not in versions["aeneas"] or CHARON_PIN not in versions["charon"]:
        parser.error("Unexpected Aeneas or Charon revision")
    if versions["nightly_rustc"] != "rustc 1.102.0-nightly (739adecd4 2026-11-24)":
        parser.error("Unexpected nightly Rust compiler; use distribution 2026-11-25")
    # The fresh Charon extraction below checks that its compiler driver loads.
    libs = [aeneas / "backends/lean/.lake/build/lib/lean", mathlib / ".lake/build/lib/lean"]
    manifest_bytes = (mathlib / "lake-manifest.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    for package in manifest["packages"]:
        package_path = mathlib / manifest["packagesDir"] / package["name"]
        if revision(package_path) != package["rev"]:
            parser.error(f"Unexpected Mathlib dependency: {package['name']}")
        lib = package_path / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    if not (libs[0] / "Aeneas.olean").is_file() or not libs[1].is_dir():
        parser.error("Missing compiled Aeneas or Mathlib library")

    def run(command, cwd, run_env, log):
        with (output / log).open("w", encoding="utf-8") as file:
            subprocess.run(command, cwd=cwd, env=run_env, stdout=file, stderr=subprocess.STDOUT,
                           check=True, timeout=args.timeout)

    with tempfile.TemporaryDirectory(prefix="axiomad-refinement-") as temp:
        build = Path(temp)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *libs]))
        rust_source = GUARDS.read_bytes()
        (build / GUARDS.name).write_bytes(rust_source)
        (source_dir / GUARDS.name).write_bytes(rust_source)
        run([str(aeneas / "charon"), "rustc", "--preset", "aeneas", "--dest", str(build),
             "--error-on-warnings", "--", "--crate-type=lib", "--edition=2021", GUARDS.name],
            build, charon_env, "charon.log")
        run([str(aeneas / "aeneas"), "-backend", "lean", "-abort-on-error", "-warnings-as-errors",
             "-dest", str(build), str(build / "native_guards.llbc")], build, env, "aeneas.log")
        registered = {Path(c["file"]).name: c for c in load_cases(RESEARCH)}
        cases = [module("NativeGuards.lean", "", []),
                 module("NativeGuardsProof.lean", "AxiomADResearch.NativeGuards",
                        ["bounded_mul_spec", "bounded_add_spec", "reverse_index_spec", "finite_word_spec",
                         "positive_word_spec", "nonzero_word_spec"], ["NativeGuards.lean"])]
        snapshots = {"NativeGuards.lean": (build / "NativeGuards.lean").read_bytes()}

        def add_reference(name):
            case = registered[name]
            cases.append({**case, "file": name,
                          "dependencies": [Path(d).name for d in case.get("dependencies", [])]})
            snapshots[name] = (RESEARCH / case["file"]).read_bytes()

        if not args.v4_only:
            add_reference("Binary64Certificate.lean")
            cases.append(module("NativeBinary64Refinement.lean", "AxiomADResearch.NativeBinary64Refinement",
                                ["finite_decode", "positive_decode", "nonzero_decode"],
                                ["NativeGuards.lean", "NativeGuardsProof.lean", "Binary64Certificate.lean"]))
        add_reference("TypedArenaContracts.lean")
        add_reference("BulkArenaContracts.lean")
        add_reference("ChronologicalArena.lean")
        cases.append(module("NativeV4Admission.lean", "AxiomADResearch.NativeV4Admission",
                                ["prior_reference_spec", "register_count_spec", "vector_width_spec",
                                 "category_valid_spec", "category_member_spec", "activity_spec",
                                 "lifetime_spec", "reusable_spec", "cell_advance_spec",
                                 "layout_end_spec", "matrix_extent_spec", "reverse_event_spec",
                                 "export_event_spec", "signed_add_spec"],
                                ["NativeGuardsProof.lean"]))
        cases.append(module("NativeV4Consequences.lean", "AxiomADResearch.NativeV4Consequences",
                                ["bounded_register_count", "output_nonempty", "category_member_nonempty",
                                 "activity_discrete", "layout_index", "layout_nonempty",
                                 "layout_complete", "layout_reject", "span_model",
                                 "reuse_model", "cell_expiration_monotone", "cell_same_event_rejected",
                                 "cell_previous_dead", "matrix_complete", "matrix_index",
                                 "reverse_event_bounds", "reverse_event_order", "export_after_reverse"],
                                ["NativeV4Admission.lean", "BulkArenaContracts.lean", "ChronologicalArena.lean"]))
        cases.append(module("NativeV4ArenaTrace.lean", "AxiomADResearch.NativeV4ArenaTrace",
                                ["cell_bridge", "project_update", "fits_bridge",
                                 "trace_sound", "trace_pairwise", "trace_no_alias",
                                 "trace_represents_run"],
                                ["NativeV4Consequences.lean"]))
        for case in cases:
            name = case["file"]
            if name not in snapshots:
                snapshots[name] = (PROOFS / name).read_bytes()
        for name, source in snapshots.items():
            (source_dir / name).write_bytes(source)
        auditor = (ROOT / "scripts/ResearchAudit.lean").read_bytes()
        (build / "ResearchAudit.lean").write_bytes(auditor)
        (source_dir / "ResearchAudit.lean").write_bytes(auditor)
        run(["lean", "-j1", "-DwarningAsError=true", f"--root={build}", "-o", "ResearchAudit.olean",
             "ResearchAudit.lean"], build, env, "audit-build.log")
        results = run_dag(cases, lambda c, _: run_one(c, snapshots, build, env, output, args.timeout), 1)
    report = {"schema_version": 1, "versions": versions, "charon_distribution_date": NIGHTLY_DATE,
              "mathlib_revision": MATHLIB_REV, "mathlib_manifest_sha256": digest(manifest_bytes),
              "rust_source_sha256": digest(rust_source), "auditor_sha256": digest(auditor),
              "v4_only": args.v4_only,
              "allowed_axioms": sorted(ALLOW), "cases": results}
    (output / "results.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return 0 if all(r["status"] == "passed" for r in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
