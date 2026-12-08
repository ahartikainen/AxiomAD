#!/usr/bin/env python3
"""Fresh DAG rebuild and kernel audit of registered research modules.

Unlike the isolated case runner, a dependency is compiled at most once per
invocation. A failed dependency blocks its dependents; it never becomes a
successful import from an old local cache. No research .olean is reused across
runs. The pinned external Lean/Mathlib cache remains a trusted dependency.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from run_mathlib_research import (ROOT, check_axioms, load_cases,
                                  write_operation_report, write_report, ALLOW)

AUDIT = re.compile(r"RESEARCH AUDIT: (\d+) declarations, (\d+) theorems, (\d+) unsafe declarations")
UNREGISTERED = re.compile(r"^UNREGISTERED THEOREM: (.+)$", re.M)
PREMISES = re.compile(r"^PREMISES: (.+)$", re.M)
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def pinned_lean_env(**overrides):
    """Use the repository pin even when Lean runs outside the checkout.

    elan resolves lean-toolchain relative to cwd; the fresh audit workspace
    intentionally has no toolchain file. Never fall back to a global default.
    A standalone Lean binary ignores ELAN_TOOLCHAIN.
    """
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    if not pin:
        raise ValueError("Empty repository Lean toolchain pin")
    return dict(os.environ, **overrides) | {"ELAN_TOOLCHAIN": pin}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def revision(path):
    return subprocess.check_output(
        ["git", "-c", f"safe.directory={path}", "-C", str(path), "rev-parse", "HEAD"],
        text=True).strip()


def instrument(source, names, native_contracts=False):
    # Lean's module header must precede all imports. Keep the original module
    # name and every other source byte, apart from the added auditor import.
    header = re.match(rb"(?:[ \t]*(?:--[^\n]*|)[ \t]*\n)*module[ \t]*\n", source)
    imports = b"import ResearchAudit\n"
    if native_contracts:
        imports += b"import NativeIntegrity\n"
    if header:
        source = source[:header.end()] + imports + source[header.end():]
    else:
        source = imports + source
    commands = "\n#auditResearch [" + ", ".join(names) + "]\n"
    commands += "\n".join(f"#print axioms {name}" for name in names) + "\n"
    if native_contracts:
        commands += "#auditNativeContracts\n"
    return source + commands.encode()


def run_one(case, snapshots, build, env, output, timeout, *, native_contracts=False):
    source = snapshots[case["file"]]
    path = build / Path(case["file"]).name
    path.write_bytes(instrument(source, case["theorems"], native_contracts))
    start = time.monotonic()
    log = case["id"] + ".log"
    status, code, text = "proof_failed", None, ""
    try:
        result = subprocess.run(
            ["lean", "-j1", "-DwarningAsError=true", f"--root={build}", "-o",
             str(path.with_suffix(".olean")), str(path)], cwd=build, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        code, text = result.returncode, result.stdout.decode(errors="replace")
    except subprocess.TimeoutExpired as exc:
        status = "timeout"
        text = (exc.stdout or b"").decode(errors="replace") + "\nTIMEOUT\n"
    except OSError as exc:
        status, text = "runner_failed", str(exc)
    axioms, missing, unexpected = check_axioms(text, case["theorems"])
    matches = AUDIT.findall(text)
    local = None
    if len(matches) == 1:
        local = dict(zip(("declarations", "theorems", "unsafe"), map(int, matches[0])))
    premise_rows = []
    premise_valid = True
    try:
        premise_rows = [json.loads(row) for row in PREMISES.findall(text)]
        premise_valid = bool(local) and len(premise_rows) == local["theorems"]
    except (ValueError, KeyError):
        premise_valid = False
    if code == 0:
        status = "passed" if local and premise_valid and not missing and not unexpected else "audit_failed"
    (output / log).write_text(text, encoding="utf-8")
    return {**case, "status": status, "seconds": round(time.monotonic()-start, 3),
            "returncode": code, "source_sha256": digest(source),
            "dependency_sha256": {d: digest(snapshots[d]) for d in case.get("dependencies", [])},
            "axioms": axioms, "missing_audits": missing, "unexpected_axioms": unexpected,
            "local_audit": local, "premise_inventory": premise_rows, "unregistered_theorems": UNREGISTERED.findall(text), "log": log}


def run_dag(cases, execute, jobs, budget=None):
    """Schedule only after all declared dependencies have passed in this run."""
    pending = {c["file"]: c for c in cases}
    done, running = {}, {}
    deadline = None if budget is None else time.monotonic() + budget

    def record(case, result):
        done[case["file"]] = result
        print(f"[{result['status']}] {case['id']} ({result.get('seconds', 0)}s)", flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            for filename, case in list(pending.items()):
                deps = case.get("dependencies", [])
                if any(d in done and done[d]["status"] != "passed" for d in deps):
                    record(case, {**case, "status": "blocked", "seconds": 0, "axioms": {}, "log": ""})
                    del pending[filename]
                elif len(running) < jobs and all(d in done for d in deps):
                    remaining = None if deadline is None else deadline - time.monotonic()
                    if remaining is not None and remaining <= 0:
                        continue
                    running[pool.submit(execute, case, remaining)] = case
                    del pending[filename]
            if running:
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in finished:
                    case = running.pop(future)
                    record(case, future.result())
            elif pending:
                if deadline is None or time.monotonic() < deadline:
                    raise RuntimeError("Invalid or cyclic research dependencies")
                for case in pending.values():
                    record(case, {**case, "status": "not_run", "seconds": 0, "axioms": {}, "log": ""})
                pending.clear()
    return [done[c["file"]] for c in cases]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--case-filter", default="")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--timeout", type=int, default=240)
    p.add_argument("--budget", type=int, help="Optional total execution budget in seconds")
    args = p.parse_args()
    if min(args.jobs, args.timeout) <= 0 or (args.budget is not None and args.budget <= 0):
        p.error("Jobs, timeout and budget must be positive")
    directory = ROOT / "research/mathlib"
    mathlib, output = args.mathlib.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    all_cases = load_cases(directory)
    selected = [c for c in all_cases if args.case_filter in c["id"]]
    if not selected:
        p.error("No research cases match filter")
    needed = {f for c in selected for f in [c["file"], *c.get("dependencies", [])]}
    cases = [c for c in all_cases if c["file"] in needed]
    core = ROOT / ".lake/build/lib/lean"
    if not (core / "AxiomAD.olean").is_file():
        p.error("Build AxiomAD library first")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT,
                                      env=pinned_lean_env(), text=True).strip()
    if LEAN_COMMIT not in version or revision(mathlib) != MATHLIB_REV:
        p.error("Unexpected Lean or Mathlib revision")
    manifest_bytes = (mathlib / "lake-manifest.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    libs = [mathlib / ".lake/build/lib/lean"]
    for package in manifest["packages"]:
        package_path = mathlib / manifest["packagesDir"] / package["name"]
        if revision(package_path) != package["rev"]:
            p.error(f"Unexpected dependency revision: {package['name']}")
        # Some Lake-only packages (e.g. Cli) are not needed by the proof cache.
        lib = package_path / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    if not libs[0].is_dir():
        p.error("Missing compiled Mathlib cache")
    snapshots = {c["file"]: (directory / c["file"]).read_bytes() for c in cases}
    source_dir = output / "sources"
    source_dir.mkdir(exist_ok=True)
    for filename, source in snapshots.items():
        (source_dir / Path(filename).name).write_bytes(source)
    auditor = (ROOT / "scripts/ResearchAudit.lean").read_bytes()
    (source_dir / "ResearchAudit.lean").write_bytes(auditor)
    with tempfile.TemporaryDirectory(prefix="axiomad-audit-") as temp:
        build = Path(temp)
        env = pinned_lean_env(LEAN_PATH=os.pathsep.join(map(str, [build, core, *libs])))
        (build / "ResearchAudit.lean").write_bytes(auditor)
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", f"--root={build}", "-o",
                        str(build / "ResearchAudit.olean"), str(build / "ResearchAudit.lean")],
                       cwd=build, env=env, check=True, timeout=args.timeout)
        results = run_dag(cases, lambda c, remaining: run_one(
            c, snapshots, build, env, output,
            args.timeout if remaining is None else min(args.timeout, remaining)), args.jobs, args.budget)
    metadata = {"schema_version": 1, "axiomad_revision": revision(ROOT),
                "mathlib_revision": MATHLIB_REV, "lean_version": version,
                "allowed_axioms": sorted(ALLOW), "filter": args.case_filter,
                "runner": "fresh-dag-kernel-audit", "auditor_sha256": digest(auditor),
                "mathlib_manifest_sha256": digest(manifest_bytes),
                "selected_cases": len(selected), "built_dependency_closure": len(cases)}
    attempted = [r for r in results if r["status"] not in {"blocked", "not_run"}]
    metadata.update(attempted=len(attempted),
                    blocked=sum(r["status"] == "blocked" for r in results),
                    not_run=sum(r["status"] == "not_run" for r in results),
                    attempted_nonpass=sum(r["status"] != "passed" for r in attempted),
                    local_declarations_audited=sum(r["local_audit"]["declarations"] for r in results
                                                   if r["status"] == "passed"),
                    local_theorems_audited=sum(r["local_audit"]["theorems"] for r in results
                                               if r["status"] == "passed"))
    metadata["operation_coverage"] = write_operation_report(directory, output, all_cases, attempted)
    # Only successful kernel audits may populate the trusted premise inventory.
    premise_path = output / "premise-inventory.jsonl"
    with premise_path.open("w", encoding="utf-8") as file:
        for result in results:
            if result["status"] == "passed":
                for item in result["premise_inventory"]:
                    file.write(json.dumps({"case": result["id"], **item}, ensure_ascii=False) + "\n")
    code = write_report(output, metadata, results)
    with (output / "report.md").open("a", encoding="utf-8") as report:
        report.write(f"\nAttempted: {len(attempted)}; blocked: {metadata['blocked']}; "
                     f"not run: {metadata['not_run']}; attempted non-passes: "
                     f"{metadata['attempted_nonpass']}.\n"
                     "Blocked, timed-out and unattempted cases are not evidence of false theorems.\n"
                     f"Local declarations audited: {metadata['local_declarations_audited']}; "
                     f"local theorem declarations: {metadata['local_theorems_audited']}.\n")
    return code


if __name__ == "__main__":
    raise SystemExit(main())
