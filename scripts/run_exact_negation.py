#!/usr/bin/env python3
"""Fresh, focused audit of the exact raw-word scalar negation public API.

No existing native build is reused: extract both Rust inputs, compile the
small dependency closure, audit kernel declarations and check the locked
contract fingerprints. The whole-operation maturity registry is separate.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from native_integrity import (ROOT, SCOPE, check_scope, source_scope,
                              fingerprints, read, write)
from run_research_audit import MATHLIB_REV, revision
from run_wire_refinement import (AENEAS_PIN, CHARON_PIN, LEAN_PIN, NIGHTLY_PIN,
                                 audit_log, check_proof_closure, digest)

VERIFY = ROOT / "research/verification"
SOURCES = VERIFY / "exact-negation"
RUST = ROOT / "research/runtime/rust/src"
LOCK = SOURCES / "contracts.lock.json"
NS = "AxiomADResearch.NativeExactNegationProof"
PROOF = "NativeExactNegationProof"
TARGETS = (
    "finite_spec", "flip_spec", "decode_one", "decode_minus_one", "decode_zero",
    "chain_words_spec", "factor_succ", "chain_value", "chain_hasDerivAt",
    "chain_deriv", "chain_second", "factor_cast", "rat_to_real",
    "exact_chain_refinement", "exact_negation_refinement",
)
DEPENDENCIES = (
    ROOT / "research/mathlib/cases/Binary64Certificate.lean",
    VERIFY / "NativeGuardsProof.lean", VERIFY / "NativeNegateWord.lean",
    VERIFY / "NativeBinary64Refinement.lean", VERIFY / "NativeBinary64Negation.lean",
)
MUTATIONS = {
    "wrong_gradient": ("gradient: 0xbff0_0000_0000_0000,", "gradient: 0x3ff0_0000_0000_0000,"),
    "wrong_parity": ("if steps % 2 == 0 {", "if steps % 2 == 1 {"),
    "wrong_finite_guard": ("% 2048 != 2047", "% 2048 != 2046"),
    "wrong_hvp": ("gradient: 0xbff0_0000_0000_0000,\n            hvp: 0,",
                  "gradient: 0xbff0_0000_0000_0000,\n            hvp: 1,"),
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("mathlib", "aeneas", "nightly", "output"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--timeout", type=int, default=300)
    p.add_argument("--memory-mib", type=int, default=8192)
    p.add_argument("--bootstrap-lock", action="store_true", help="Create a new lock only; never overwrite")
    p.add_argument("--mutations", action="store_true", help="Challenge proofs with fresh mutated extraction")
    args = p.parse_args()
    if args.timeout <= 0 or args.memory_mib <= 0:
        p.error("timeout and memory must be positive")
    if args.bootstrap_lock and LOCK.exists():
        p.error("refusing to overwrite an existing lock")
    if not args.bootstrap_lock and not LOCK.is_file():
        p.error("missing reviewed exact negation lock")
    check_scope(read(SCOPE)["files"], source_scope())
    if (RUST / "lib.rs").read_text().count("pub mod exact_negation;") != 1:
        raise ValueError("exact public module binding missing")
    out, mathlib, aeneas, nightly = (getattr(args, x).resolve() for x in
                                     ("output", "mathlib", "aeneas", "nightly"))
    if revision(mathlib) != MATHLIB_REV:
        raise ValueError("unexpected Mathlib revision")
    manifest = read(mathlib / "lake-manifest.json")
    libraries = [aeneas / "backends/lean/.lake/build/lib/lean", mathlib / ".lake/build/lib/lean"]
    for package in manifest["packages"]:
        path = mathlib / manifest["packagesDir"] / package["name"]
        if revision(path) != package["rev"]:
            raise ValueError(f"unexpected Mathlib package revision: {package['name']}")
        lib = path / ".lake/build/lib/lean"
        if lib.is_dir():
            libraries.append(lib)
    out.mkdir(parents=True, exist_ok=False)
    build = out / "build"
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *libraries])), CARGO_NET_OFFLINE="true")
    renv = dict(env, PATH=str(nightly / "bin") + os.pathsep + env["PATH"],
                LD_LIBRARY_PATH=os.pathsep.join(filter(None, [str(nightly / "lib"), env.get("LD_LIBRARY_PATH")])),
                CHARON_TOOLCHAIN_IS_IN_PATH="1")
    report = {"status": "incomplete", "scope": "public raw binary64 scalar negation and negation chain",
              "whole_group_l4_promotions": 0, "scoped_l4_paths": 0, "versions": {}, "modules": {}, "mutations": {}}

    def run(command, label, cwd=build, run_env=env, expect_failure=False):
        print(label, flush=True)
        log = out / (label + ".log")
        with log.open("w", encoding="utf-8") as fp:
            r = subprocess.run(list(map(str, command)), cwd=cwd, env=run_env,
                               stdout=fp, stderr=subprocess.STDOUT, timeout=args.timeout)
        text = log.read_text(encoding="utf-8", errors="replace")
        if expect_failure:
            # A linter warning promoted to an error is not proof rejection.
            if r.returncode != 1 or not re.search(r"error: (unsolved goals|Type mismatch|type mismatch|Tactic .* failed)", text):
                raise ValueError(f"expected a semantic Lean proof error, not success, a linter or a tool failure: {label}")
        elif r.returncode != 0:
            raise ValueError(f"command failed: {label}; see {log}")
        return text

    def extract(stem, module, cwd=build, label=None):
        label = label or stem
        run([aeneas / "charon", "rustc", "--preset", "aeneas", "--dest", cwd,
             "--error-on-warnings", "--", "--crate-type=lib", "--edition=2021", stem + ".rs"],
            label + "-charon", cwd, renv)
        run([aeneas / "aeneas", "-backend", "lean", "-abort-on-error", "-warnings-as-errors",
             "-dest", cwd, cwd / (stem + ".llbc")], label + "-aeneas", cwd)
        return cwd / (module + ".lean")

    def compile_lean(name, cwd=build, run_env=env, label=None, expect_failure=False):
        return run(["lean", "-j1", f"-M{args.memory_mib}", "-DwarningAsError=true",
                    f"--root={cwd}", "-o", name + ".olean", name + ".lean"],
                   label or name, cwd, run_env, expect_failure)

    def audit_module(name, targets, fresh=True):
        path = build / (name + ".lean")
        source = path.read_text(encoding="utf-8")
        if source.startswith("-- THIS FILE WAS AUTOMATICALLY GENERATED"):
            source = source.replace("public import Aeneas\n", "public import Aeneas\npublic import ResearchAudit\npublic import NativeIntegrity\n", 1)
        else:
            source = "import ResearchAudit\nimport NativeIntegrity\n" + source
        source += "\n#auditResearch [" + ", ".join(targets) + "]\n"
        source += "".join("#print axioms " + n + "\n" for n in targets)
        source += "#auditNativeContracts\n"
        path.write_text(source, encoding="utf-8")
        text = compile_lean(name)
        if fresh:
            info = audit_log(text, targets, name)
        else:
            # The existing generated NativeGuards contains unrelated unsafe
            # code-generation helpers. Only its safe proof closure is used.
            # ResearchAudit checks every declaration for unexpected axioms.
            rows = [json.loads(line.split("NATIVE DECL: ", 1)[1])
                    for line in text.splitlines() if "NATIVE DECL: " in line]
            matches = re.findall(r"RESEARCH AUDIT: (\d+) declarations, (\d+) theorems, (\d+) unsafe declarations", text)
            if len(matches) != 1 or len(rows) != int(matches[0][0]):
                raise ValueError(f"incomplete dependency inventory: {name}")
            if any(row["kind"] == "axiom" for row in rows):
                raise ValueError(f"unexpected local axiom: {name}")
            info = {"kernel_declarations": rows, "axioms": {}, "declarations": len(rows),
                    "target_theorems": 0, "dependency_only": True}
        report["modules"][name] = info
        return text

    try:
        for command, label, pin, e in (
            (["lean", "--version"], "lean-version", LEAN_PIN, env),
            ([aeneas / "aeneas", "-version"], "aeneas-version", AENEAS_PIN, env),
            ([aeneas / "charon", "version"], "charon-version", CHARON_PIN, renv),
            ([nightly / "bin/rustc", "--version"], "rustc-version", NIGHTLY_PIN, renv),
        ):
            version = run(command, label, run_env=e).strip()
            if pin not in version:
                raise ValueError(f"unexpected {label}: {version}")
            report["versions"][label] = version
        report["versions"]["mathlib"] = MATHLIB_REV
        for name in ("ResearchAudit", "NativeIntegrity"):
            shutil.copyfile(ROOT / "scripts" / (name + ".lean"), build / (name + ".lean"))
            compile_lean(name)
        for stem, module in (("native_guards", "NativeGuards"), ("exact_negation", "ExactNegation")):
            shutil.copyfile(RUST / (stem + ".rs"), build / (stem + ".rs"))
            extracted = extract(stem, module)
            if stem == "exact_negation" and extracted.read_bytes() != (SOURCES / extracted.name).read_bytes():
                raise ValueError("fresh public extraction differs from the reviewed snapshot")
            shutil.copyfile(extracted, out / extracted.name)
        audit_module("NativeGuards", [], fresh=False)
        for path in DEPENDENCIES:
            shutil.copyfile(path, build / path.name)
            audit_module(path.stem, [], fresh=False)
        audit_module("ExactNegation", [])
        source = (SOURCES / (PROOF + ".lean")).read_text(encoding="utf-8")
        if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(TARGETS):
            raise ValueError("unexpected registered proof inventory")
        (build / (PROOF + ".lean")).write_text(source, encoding="utf-8")
        text = audit_module(PROOF, [NS + "." + n for n in TARGETS])
        check_proof_closure(report["modules"])
        premises = {row["theorem"]: row["premises"] for row in
                    (json.loads(line.split("PREMISES: ", 1)[1]) for line in text.splitlines() if "PREMISES: " in line)}
        for name in ("exact_chain_refinement", "exact_negation_refinement"):
            if premises.get(NS + "." + name) != []:
                raise ValueError(f"public theorem has an extra premise: {name}")
        rows = {r["name"]: dict(r, module=name + ".lean") for name, m in report["modules"].items()
                for r in m["kernel_declarations"]}
        reg = {"modules": [{"kind": "native", "namespace": NS, "theorems": list(TARGETS)}], "algorithms": []}
        fps = fingerprints(rows, reg, full=True)
        sources = [RUST / "native_guards.rs", RUST / "exact_negation.rs", SOURCES / "ExactNegation.lean", *DEPENDENCIES]
        observed = {"schema_version": 1,
                    "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
                    "contracts": {n: v["sha256"] for n, v in fps.items()}}
        report["contract_fingerprints"] = observed
        if not args.bootstrap_lock and read(LOCK) != observed:
            raise ValueError("exact negation contract or dependency lock mismatch")
        if args.mutations:
            original = (RUST / "exact_negation.rs").read_text(encoding="utf-8")
            for name, (old, new) in MUTATIONS.items():
                if original.count(old) != 1:
                    raise ValueError(f"mutation anchor changed: {name}")
                directory = out / ("mutation-" + name)
                directory.mkdir()
                (directory / "exact_negation.rs").write_text(original.replace(old, new), encoding="utf-8")
                menv = dict(env, LEAN_PATH=str(directory) + os.pathsep + env["LEAN_PATH"])
                extract("exact_negation", "ExactNegation", directory, name)
                compile_lean("ExactNegation", directory, menv, name + "-translation")
                (directory / (PROOF + ".lean")).write_text(source, encoding="utf-8")
                compile_lean(PROOF, directory, menv, name + "-proof", expect_failure=True)
                report["mutations"][name] = "kernel proof rejected"
        if args.bootstrap_lock:
            # Write only after the requested checks have all completed.
            if LOCK.exists():
                raise ValueError("refusing to overwrite an existing lock")
            write(LOCK, observed)
        report["contract_lock_matches"] = True
        report.update(status="passed", scoped_l4_paths=1, target_theorems=len(TARGETS),
                      new_declarations=sum(report["modules"][name]["declarations"] for name in ("ExactNegation", PROOF)),
                      public_theorem_extra_premises=0, unexpected_axioms=0)
        print("PASS: exact public raw-word negation; 15 locked targets; no additional premises.", flush=True)
    finally:
        (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        print(f"Exact negation audit failed: {e}", file=sys.stderr)
        sys.exit(1)
