#!/usr/bin/env python3
"""Run independent Lean research cases and audit their declared theorems."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]")
NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")


def load_cases(directory):
    manifest = json.loads((directory / "cases.json").read_text(encoding="utf-8"))
    if manifest.get("schema_version") != 1:
        raise ValueError("Unsupported research case schema")
    imports = {
        line.strip()
        for line in (directory / "imports.txt").read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    }
    ids, names, registered = set(), set(), {}
    local_modules = {Path(case["file"]).stem for case in manifest["cases"]}
    cases = manifest["cases"]
    if len(local_modules) != len(cases):
        raise ValueError("Research module names must be unique")
    for case in cases:
        case_id = case["id"]
        if not re.fullmatch(r"[a-z0-9][a-z0-9-]*", case_id) or case_id in ids:
            raise ValueError(f"Invalid or duplicate case ID: {case_id}")
        ids.add(case_id)
        path = (directory / case["file"]).resolve()
        if not path.is_relative_to(directory.resolve()) or path.suffix != ".lean":
            raise ValueError(f"Invalid Lean file: {path}")
        source = path.read_text(encoding="utf-8")
        for module in re.findall(r"^(?:public\s+)?import\s+(Mathlib(?:\.[\w.]+)?)\s*$", source, re.M):
            if module not in imports and "Mathlib" not in imports:
                raise ValueError(f"Add {module} to imports.txt for {case_id}")
        dependencies = case.get("dependencies", [])
        if not isinstance(dependencies, list) or len(set(dependencies)) != len(dependencies):
            raise ValueError(f"Invalid dependencies for {case_id}")
        ready = set()
        for dependency in dependencies:
            if dependency not in registered or not set(registered[dependency].get("dependencies", [])) <= ready:
                raise ValueError(f"Unregistered or out-of-order dependency {dependency} for {case_id}")
            ready.add(dependency)
        required = {module for module in re.findall(r"^(?:public\s+)?import\s+(\w+)\s*$", source, re.M)
                    if module in local_modules}
        if not required <= {Path(name).stem for name in ready}:
            raise ValueError(f"Undeclared research import for {case_id}")
        if case["file"] in registered:
            raise ValueError(f"Duplicate research source: {case['file']}")
        registered[case["file"]] = case
        if not case["theorems"]:
            raise ValueError(f"No declared theorem to audit: {case_id}")
        for name in case["theorems"]:
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", name) or name in names:
                raise ValueError(f"Invalid or duplicate theorem: {name}")
            names.add(name)
    if not cases:
        raise ValueError("No research cases")
    return cases


def check_axioms(output, expected):
    found = {name: {a.strip() for a in axioms.split(",") if a.strip()}
             for name, axioms in AXIOMS.findall(output)}
    found.update({name: set() for name in NO_AXIOMS.findall(output)})
    missing = set(expected) - found.keys()
    unexpected = {name: sorted(found[name] - ALLOW) for name in expected
                  if name in found and found[name] - ALLOW}
    audit = {name: sorted(found[name]) for name in expected if name in found}
    return audit, sorted(missing), unexpected


def run_case(case, directory, mathlib, core_lib, output, timeout):
    """Compile an isolated case and append kernel axiom queries for its theorems."""
    source = (directory / case["file"]).read_bytes()
    start = time.monotonic()
    text = ""
    status = "proof_failed"
    returncode = None
    audit, missing, unexpected = {}, [], {}
    dependency_hashes = {}
    with tempfile.TemporaryDirectory(prefix="axiomad-research-") as temp:
        path = Path(temp) / Path(case["file"]).name
        queries = "\n".join(f"#print axioms {name}" for name in case["theorems"])
        path.write_bytes(source + b"\n\n" + queries.encode("utf-8") + b"\n")
        command = [
            "lake", "env", "bash", "-c",
            'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"',
            "research-lean", str(core_lib), "-DwarningAsError=true", str(path),
        ]
        try:
            # Compile declared earlier research modules in a private directory.
            # Dependencies never rely on stale .olean files or case order at run time.
            for dependency in case.get("dependencies", []):
                dep_source = (directory / dependency).read_bytes()
                dep_path = Path(temp) / Path(dependency).name
                dep_path.write_bytes(dep_source)
                dependency_hashes[dependency] = hashlib.sha256(dep_source).hexdigest()
                dep_command = command[:-2] + ["-DwarningAsError=true", f"--root={temp}",
                    "-o", str(dep_path.with_suffix(".olean")), str(dep_path)]
                dep_command[6] = f"{temp}:{core_lib}"
                dep_result = subprocess.run(dep_command, cwd=mathlib, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, timeout=timeout, check=False)
                text += f"Dependency: {dependency}\n" + dep_result.stdout.decode("utf-8", errors="replace")
                if dep_result.returncode:
                    returncode = dep_result.returncode
                    raise RuntimeError(f"Research dependency compilation failed: {dependency}")
            if dependency_hashes:
                command[6] = f"{temp}:{core_lib}"
            result = subprocess.run(command, cwd=mathlib, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=timeout, check=False)
            text += result.stdout.decode("utf-8", errors="replace")
            returncode = result.returncode
            audit, missing, unexpected = check_axioms(text, case["theorems"])
            if returncode == 0:
                status = "passed" if not missing and not unexpected else "audit_failed"
        except subprocess.TimeoutExpired as exc:
            text += (exc.stdout or b"").decode("utf-8", errors="replace")
            text += f"\nTIMEOUT: exceeded {timeout} seconds\n"
            status = "timeout"
        except RuntimeError as exc:
            text += f"{exc}\n"
        except OSError as exc:
            text += f"Unable to run Lean: {exc}\n"
            status = "runner_failed"
    elapsed = round(time.monotonic() - start, 3)
    log_name = f"{case['id']}.log"
    (output / log_name).write_text(text, encoding="utf-8")
    print(f"[{status}] {case['id']} ({elapsed:.3f}s)", flush=True)
    if text:
        print(text.rstrip(), flush=True)
    return {
        **case, "status": status, "seconds": elapsed, "returncode": returncode,
        "source_sha256": hashlib.sha256(source).hexdigest(), "dependency_sha256": dependency_hashes, "axioms": audit,
        "missing_audits": missing, "unexpected_axioms": unexpected, "log": log_name,
    }


def revision(path):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()


def write_operation_report(directory, output, all_cases, results):
    """Record proof-case associations, never operation implementation coverage."""
    inventory = directory / "corpus_operations.csv"
    with inventory.open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    registered = {row["operation"]: [] for row in rows}
    for case in all_cases:
        for op in set(case["operations"]):
            if op in registered:
                registered[op].append(case["id"])
    observed = {case["id"]: case for case in results}
    counts = {"associated_operations": 0, "attempted_operations": 0,
              "operations_with_passed_case": 0, "operations_with_failed_case": 0}
    for row in rows:
        ids = sorted(registered[row["operation"]])
        attempted = [i for i in ids if i in observed]
        passed = [i for i in attempted if observed[i]["status"] == "passed"]
        failed = [i for i in attempted if observed[i]["status"] != "passed"]
        counts["associated_operations"] += bool(ids)
        counts["attempted_operations"] += bool(attempted)
        counts["operations_with_passed_case"] += bool(passed)
        counts["operations_with_failed_case"] += bool(failed)
        status = ("no_registered_case" if not ids else
                  "not_selected" if not attempted else
                  "some_passed_some_failed" if passed and failed else
                  "passed_cases" if passed else "failed_cases")
        row.update(registered_cases=len(ids), attempted_cases=len(attempted),
                   passed_cases=len(passed), failed_cases=len(failed), case_status=status,
                   registered_ids=";".join(ids), passed_ids=";".join(passed),
                   failed_ids=";".join(failed))
    with (output / "operation-coverage.csv").open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    # Copy the exact inventory used for this run, even for filtered runs.
    (output / "corpus_operations.csv").write_bytes(inventory.read_bytes())
    return {"corpus_operation_names": len(rows), **counts}


def write_report(output, metadata, results):
    passed = sum(case["status"] == "passed" for case in results)
    audited = sum(len(case["axioms"]) for case in results if case["status"] == "passed")
    report = {**metadata, "cases": results, "passed": passed,
              "failed": len(results) - passed, "audited_theorems_passed": audited}
    (output / "results.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    lines = ["# AxiomAD Mathlib research", "",
             f"**{passed}/{len(results)} cases passed; {audited} listed theorems passed axiom audit.**", "",
             f"- AxiomAD revision: `{metadata['axiomad_revision']}`",
             f"- Mathlib revision: `{metadata['mathlib_revision']}`",
             f"- Lean: `{metadata['lean_version']}`", "",
             "| Case | Result | Seconds | Theorems listed | Log |",
             "|---|---|---:|---:|---|"]
    for case in results:
        lines.append(f"| {case['id']} | {case['status']} | {case['seconds']:.3f} | "
                     f"{len(case['theorems'])} | `{case['log']}` |")
    coverage = metadata.get("operation_coverage")
    if coverage is not None:
        lines += ["", "## Corpus operation associations", "",
                  f"- Corpus operation names: {coverage['corpus_operation_names']}",
                  f"- With registered research cases: {coverage['associated_operations']}",
                  f"- With attempted cases in this run: {coverage['attempted_operations']}",
                  f"- With at least one passed case: {coverage['operations_with_passed_case']}",
                  f"- With at least one failed case: {coverage['operations_with_failed_case']}",
                  "", "These are case-to-operation associations, not verified implementations.",
                  "Passed and failed sets may overlap; unselected cases are not failures.",
                  "See operation-coverage.csv and individual case scopes in results.json."]
    lines += ["", "A pass means Lean checked the listed statements without warnings and",
              "their reported axioms are within the allowed Lean foundation.",
              "This is not evidence of floating-point accuracy, planner integration,",
              "or performance improvement.", ""]
    (output / "report.md").write_text("\n".join(lines), encoding="utf-8")
    return 0 if passed == len(results) else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--case-filter", default="", help="Case ID substring")
    parser.add_argument("--timeout", type=int, default=180, help="Seconds per Lean invocation")
    args = parser.parse_args()
    directory = ROOT / "research/mathlib"
    mathlib, output = args.mathlib.resolve(), args.output.resolve()
    core_lib = ROOT / ".lake/build/lib/lean"
    output.mkdir(parents=True, exist_ok=True)
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    all_cases = load_cases(directory)
    cases = [case for case in all_cases if args.case_filter in case["id"]]
    if not cases:
        parser.error("No research cases match the filter")
    if not core_lib.is_dir():
        parser.error("Build the AxiomAD library first: lake --no-cache --wfail build AxiomAD")
    metadata = {
        "schema_version": 1,
        "axiomad_revision": revision(ROOT),
        "mathlib_revision": revision(mathlib),
        "lean_version": subprocess.check_output(["lean", "--version"], cwd=mathlib, text=True).strip(),
        "allowed_axioms": sorted(ALLOW), "filter": args.case_filter,
    }
    # Keep a complete small source snapshot alongside the results.
    snapshots = output / "sources"
    snapshots.mkdir(exist_ok=True)
    for case in cases:
        for filename in [case["file"], *case.get("dependencies", [])]:
            (snapshots / Path(filename).name).write_bytes((directory / filename).read_bytes())
    results = [run_case(case, directory, mathlib, core_lib, output, args.timeout)
               for case in cases]
    metadata["operation_coverage"] = write_operation_report(directory, output, all_cases, results)
    return write_report(output, metadata, results)


if __name__ == "__main__":
    raise SystemExit(main())
