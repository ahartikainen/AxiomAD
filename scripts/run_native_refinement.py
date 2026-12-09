#!/usr/bin/env python3
"""Re-extract actual shared Rust guards and check their Lean refinement.

Uses the installed, pinned offline toolchains. Does not download dependencies
or reuse generated AxiomAD definitions from another invocation.
"""

import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import subprocess
import tempfile

from run_mathlib_research import ROOT, ALLOW, load_cases
from run_research_audit import (LEAN_COMMIT, MATHLIB_REV, digest, revision, run_dag, run_one,
                                pinned_lean_env)
from native_integrity import (SCOPE, REGISTRY, load_registry, read, source_scope,
                              check_scope, check_caller_inventory, parse_declarations, fingerprints, proof_dependencies,
                              verify_or_update_lock, write, CONTRACTS)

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
    parser.add_argument("--update-contract-lock", action="store_true",
                        help="Bootstrap or append to the reviewed lock after a full successful audit")
    parser.add_argument("--budget-input", type=Path,
                        help="Execute the bound arithmetic budget JSON adapter after the full proof build")
    parser.add_argument("--verifier-build", type=Path,
                        help="Retain a full proof build in a new directory for the certified API")
    parser.add_argument("--certified-probe", type=Path,
                        help="Exercise the compiled certified_arithmetic Rust probe after the full proof build")
    args = parser.parse_args()
    if args.v4_only and (args.verifier_build is not None or args.certified_probe is not None):
        parser.error("the certified workspace requires the full native dependency build")
    if args.v4_only and args.budget_input is not None:
        parser.error("the budget adapter requires the full native dependency build")
    if args.v4_only and args.update_contract_lock:
        parser.error("a focused audit cannot update the contract lock")
    registry = load_registry()
    check_caller_inventory(registry)
    scope = source_scope()
    check_scope(read(SCOPE)["files"], scope)
    if args.timeout <= 0:
        parser.error("timeout must be positive")
    mathlib, aeneas, nightly, output = (getattr(args, n).resolve() for n in
                                      ("mathlib", "aeneas", "nightly", "output"))
    output.mkdir(parents=True, exist_ok=True)
    source_dir = output / "sources"
    source_dir.mkdir(exist_ok=True)
    env = pinned_lean_env()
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

    retained = args.verifier_build.resolve() if args.verifier_build else None
    if retained is not None:
        # Never populate an existing or stale installation. Only a successful
        # complete lock audit publishes verifier-installation.json.
        retained.mkdir(parents=True, exist_ok=False)
    build_context = nullcontext(str(retained)) if retained else tempfile.TemporaryDirectory(prefix="axiomad-refinement-")
    with build_context as temp:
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
        cases = []
        snapshots = {"NativeGuards.lean": (build / "NativeGuards.lean").read_bytes()}
        for entry in registry["modules"]:
            if entry.get("full_only") and args.v4_only:
                continue
            name = entry["file"]
            if entry["kind"] == "reference":
                case = registered[name]
                cases.append({**case, "file": name,
                              "dependencies": [Path(d).name for d in case.get("dependencies", [])]})
                snapshots[name] = (RESEARCH / case["file"]).read_bytes()
            else:
                cases.append(module(name, entry["namespace"], entry["theorems"], entry["dependencies"]))
        case_files = {case["file"] for case in cases}
        for case in cases:
            if not set(case.get("dependencies", [])) <= case_files:
                parser.error(f"unregistered native proof dependency in {case['file']}")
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
        integrity = (ROOT / "scripts/NativeIntegrity.lean").read_bytes()
        (build / "NativeIntegrity.lean").write_bytes(integrity)
        (source_dir / "NativeIntegrity.lean").write_bytes(integrity)
        run(["lean", "-j1", "-DwarningAsError=true", f"--root={build}", "-o", "NativeIntegrity.olean",
             "NativeIntegrity.lean"], build, env, "integrity-build.log")
        results = run_dag(cases, lambda c, _: run_one(c, snapshots, build, env, output, args.timeout,
                                                    native_contracts=True), 1)
        # The production adapter imports this pure text codec. Compile it from
        # the same source independently audited by run_wire_refinement.py.
        text_codec = PROOFS / "wire-refinement/NativeCertifiedText.lean"
        if not args.v4_only and all(r["status"] == "passed" for r in results):
            (build / text_codec.name).write_bytes(text_codec.read_bytes())
            (source_dir / text_codec.name).write_bytes(text_codec.read_bytes())
            run(["lean", "-j1", "-DwarningAsError=true", f"--root={build}", "-o",
                 "NativeCertifiedText.olean", text_codec.name], build, env, "certified-text-build.log")
        budget_evidence = None
        if args.budget_input is not None and all(r["status"] == "passed" for r in results):
            adapter = ROOT / "scripts/NativeBudgetCheck.lean"
            request = args.budget_input.resolve()
            (source_dir / adapter.name).write_bytes(adapter.read_bytes())
            (source_dir / "budget-requests.json").write_bytes(request.read_bytes())
            run(["lean", "-j1", "-DwarningAsError=true", "--run", str(adapter),
                 str(request)], build, env, "budget-check.json")
            budget_evidence = {"adapter_sha256": digest(adapter.read_bytes()),
                               "input_sha256": digest(request.read_bytes()),
                               "result_sha256": digest((output / "budget-check.json").read_bytes())}
        certified_evidence = None
        if args.certified_probe is not None and all(r["status"] == "passed" for r in results):
            adapter = ROOT / "scripts/NativeCertifiedWorkspace.lean"
            lean = Path(version(["lean", "--print-prefix"], env)) / "bin/lean"
            probe_env = dict(env, AXIOMAD_LEAN=str(lean), AXIOMAD_CERT_ADAPTER=str(adapter),
                             AXIOMAD_CERT_TIMEOUT_MS="120000")
            subprocess.run([os.environ.get("PYTHON", "python3"), str(ROOT / "scripts/check_certified_workspace.py"),
                            str(output / "certified-fixtures"), str(args.certified_probe.resolve()), "--workers", "1"],
                           env=probe_env, check=True, timeout=max(1800, args.timeout))
            certified_evidence = read(output / "certified-fixtures/summary.json")
            (source_dir / adapter.name).write_bytes(adapter.read_bytes())
    report = {"schema_version": 2, "axiomad_revision": revision(ROOT),
              "registry_sha256": digest(REGISTRY.read_bytes()), "rust_scope": scope,
              "working_tree_status": subprocess.check_output(["git", "-C", str(ROOT), "status", "--porcelain"], text=True),
              "integrity_auditor_sha256": digest(integrity), "versions": versions, "charon_distribution_date": NIGHTLY_DATE,
              "mathlib_revision": MATHLIB_REV, "mathlib_manifest_sha256": digest(manifest_bytes),
              "rust_source_sha256": digest(rust_source), "auditor_sha256": digest(auditor),
              "v4_only": args.v4_only,
              "allowed_axioms": sorted(ALLOW), "cases": results}
    if budget_evidence is not None:
        report["budget_execution"] = budget_evidence
    if certified_evidence is not None:
        report["certified_workspace_execution"] = certified_evidence
    report["contract_integrity"] = "not_checked"
    code = 1
    if all(r["status"] == "passed" for r in results):
        try:
            check_scope(scope, source_scope())
            # Pin the specification/extraction TCB. CI checks the exact Aeneas
            # release archive digest; the external Lean/Mathlib cache is trusted.
            pins = {"lean_commit": LEAN_COMMIT, "mathlib_revision": MATHLIB_REV,
                    "mathlib_manifest_sha256": digest(manifest_bytes), "aeneas": AENEAS_PIN,
                    "charon": CHARON_PIN, "nightly": NIGHTLY_DATE}
            rows = parse_declarations(results, output)
            observed = fingerprints(rows, registry, full=not args.v4_only)
            lock = verify_or_update_lock(observed, registry, pins, full=not args.v4_only,
                                         update=args.update_contract_lock)
            write(output / "contract-fingerprints.json", lock)
            write(output / "proof-dependencies.json", proof_dependencies(rows, observed))
            report["contract_lock_sha256"] = digest(CONTRACTS.read_bytes())
            report["contract_integrity"] = "passed"
            report["native_contracts_checked"] = len(observed)
            report["native_helpers_checked"] = len(registry["algorithms"])
            code = 0
        except (ValueError, KeyError) as exc:
            report["contract_integrity"] = "failed"
            report["contract_error"] = str(exc)
            print(f"Contract integrity failed: {exc}", flush=True)
    if code == 0 and retained is not None:
        adapter = ROOT / "scripts/NativeCertifiedWorkspace.lean"
        installed = retained / adapter.name
        installed.write_bytes(adapter.read_bytes())
        installation = {"lean": str(Path(version(["lean", "--print-prefix"], env)) / "bin/lean"),
                        "adapter": str(installed), "adapter_sha256": digest(installed.read_bytes()),
                        "lean_path": env["LEAN_PATH"], "contract_lock_sha256": report["contract_lock_sha256"],
                        "revision": report["axiomad_revision"],
                        "text_codec_sha256": digest((retained / "NativeCertifiedText.lean").read_bytes()),
                        "trust": "Local trusted pinned installation; do not modify."}
        write(retained / "verifier-installation.json", installation)
        write(output / "verifier-installation.json", installation)
    write(output / "results.json", report)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
