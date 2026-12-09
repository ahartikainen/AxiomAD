#!/usr/bin/env python3
"""Fresh extraction and strict kernel audit of integer-only rounded binary64 primitives.

This audit is separate from the complete V4 caller/graph and L4 maturity audit.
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
SOURCES = VERIFY / "rounded-arithmetic"
RUST = ROOT / "research/runtime/rust/src"
LOCK = SOURCES / "contracts.lock.json"
PROOF = "NativeRoundedArithmeticProof"
TARGETS = (
    'midpoint_coeff',
    'midpoint_strictMono',
    'boundary_strictMono',
    'goesRight_down',
    'cut_unique',
    'round_midpoints_loop_spec',
    'round_midpoints_spec',
    'rounded_ratio_word_spec',
    'realCut_nearest',
    'cut_real',
    'linear_cut_nearest',
    'squared_cut_nearest',
    'nearestExtended_finite',
    'ratio_nearest_post',
    'rounded_ratio_nearest',
    'rounded_ratio_zero_denominator',
    'rounded_mul_words_spec',
    'rounded_div_words_spec',
    'sqrt_tail_spec',
    'rounded_sqrt_words_spec',
    'scaledSigned_abs',
    'scaledSigned_sum',
    'sum_round_tail_spec',
    'rounded_add_words_spec',
    'rounded_sub_words_spec',
    'rounded_fma_words_spec',
    'fma_exact_target',
)
DEPENDENCIES = (
    ROOT / "research/mathlib/cases/Binary64Certificate.lean",
    VERIFY / "NativeGuardsProof.lean", VERIFY / "NativeNegateWord.lean",
    VERIFY / "NativeBinary64Refinement.lean", VERIFY / "NativeBinary64Negation.lean",
    VERIFY / "NativeBinary64Scale.lean", VERIFY / "NativeBinary64Cells.lean",
    VERIFY / "NativeBinary64Arithmetic.lean", VERIFY / "NativeBinary64Dispatch.lean",
    VERIFY / "NativeBinary64Rounding.lean",
)


def split_extension(original, extended):
    """Keep the old generated declarations exactly intact; import them instead."""
    def blocks(s):
        if s.count("\nend native_guards") != 1:
            raise ValueError("unexpected extraction namespace layout")
        return re.split(r"\n(?=/-- \[native_guards::)", s.split("\nend native_guards")[0])
    ob, nb = blocks(original), blocks(extended)
    om = {x.splitlines()[0]: x.strip() for x in ob[1:]}
    nm = {x.splitlines()[0]: x.strip() for x in nb[1:]}
    if len(om) != len(ob)-1 or len(nm) != len(nb)-1 or ob[0] != nb[0]:
        raise ValueError("unexpected generated declaration layout")
    if any(nm.get(k) != v for k, v in om.items()):
        raise ValueError("extension modified previously extracted declarations")
    if not nm.keys()-om.keys() or not all("rounded_arithmetic" in k for k in nm.keys()-om.keys()):
        raise ValueError("unexpected generated extension declarations")
    head = nb[0].replace("public import Aeneas", "public import NativeGuards")
    return (head + "\n" + "\n".join(x for x in nb[1:] if x.splitlines()[0] not in om)
            + "\nend native_guards\n"), len(om), len(nm)-len(om)



def locked_contracts(modules):
    check_proof_closure(modules)
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + PROOF,
                        "theorems": list(TARGETS)}], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    sources = [RUST / "native_guards.rs", RUST / "rounded_arithmetic.rs",
               SOURCES / "RoundedArithmetic.lean", *DEPENDENCIES]
    return {"schema_version": 1,
            "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("mathlib", "aeneas", "nightly", "output"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--timeout", type=int, default=300)
    p.add_argument("--memory-mib", type=int, default=8192)
    p.add_argument("--bootstrap-lock", action="store_true", help="Create a new lock only; never overwrite")
    p.add_argument("--wide", action="store_true", help="Also audit the unrestricted finite add/sub/FMA extension")
    p.add_argument("--bootstrap-wide-lock", action="store_true", help="Create only the new wide extension lock")
    p.add_argument("--v4", action="store_true", help="Audit the production integer V4 dispatch and local negation helpers")
    p.add_argument("--bootstrap-v4-lock", action="store_true", help="Create only the new V4 extension lock")
    p.add_argument("--negation-graph", action="store_true", help="Audit the exact scalar negation/literal graph engine")
    p.add_argument("--bootstrap-negation-graph-lock", action="store_true", help="Create only the new graph lock")
    args = p.parse_args()
    if args.bootstrap_negation_graph_lock and not args.negation_graph:
        p.error("--bootstrap-negation-graph-lock requires --negation-graph")
    if args.negation_graph:
        if not args.v4:
            p.error("--negation-graph requires --v4")
        from run_v4_negation_graph import LOCK as GRAPH_LOCK, audit_graph
        if args.bootstrap_negation_graph_lock == GRAPH_LOCK.exists():
            p.error("graph lock must exist for an ordinary audit and must not exist for bootstrap")
    if args.bootstrap_v4_lock and not args.v4:
        p.error("--bootstrap-v4-lock requires --v4")
    if args.v4:
        if not args.wide:
            p.error("--v4 requires --wide")
        from run_v4_arithmetic import LOCK as V4_LOCK, audit_v4
        if args.bootstrap_v4_lock == V4_LOCK.exists():
            p.error("V4 lock must exist for an ordinary audit and must not exist for bootstrap")
    if args.bootstrap_wide_lock and not args.wide:
        p.error("--bootstrap-wide-lock requires --wide")
    if args.wide:
        from run_wide_rounded_arithmetic import LOCK as WIDE_LOCK, audit_wide
        if args.bootstrap_wide_lock == WIDE_LOCK.exists():
            p.error("wide lock must exist for an ordinary audit and must not exist for bootstrap")
    if args.timeout <= 0 or args.memory_mib <= 0:
        p.error("timeout and memory must be positive")
    if args.bootstrap_lock and LOCK.exists():
        p.error("refusing to overwrite an existing lock")
    if not args.bootstrap_lock and not LOCK.is_file():
        p.error("missing reviewed rounded arithmetic lock")
    check_scope(read(SCOPE)["files"], source_scope())
    if (RUST / "lib.rs").read_text().count("pub mod rounded_arithmetic;") != 1:
        raise ValueError("rounded public module binding missing")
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
    report = {"status": "incomplete", "scope": "integer nearest-even raw binary64 primitive arithmetic",
              "whole_group_l4_promotions": 0, "complete_finite_admission_promotions": 0, "versions": {}, "modules": {}, "extraction": {}}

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
            source = re.sub(r"(?m)^public import ([A-Za-z0-9_.]+)$", r"public import \1\npublic import ResearchAudit\npublic import NativeIntegrity", source, count=1)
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
        shutil.copyfile(RUST / "native_guards.rs", build / "native_guards.rs")
        extracted = extract("native_guards", "NativeGuards")
        original = extracted.read_text(encoding="utf-8")
        shutil.copyfile(extracted, out / extracted.name)
        extension = out / "extension"
        extension.mkdir()
        (extension / "native_guards.rs").write_text(
            (RUST / "native_guards.rs").read_text(encoding="utf-8") +
            "\nextern crate self as native_guards;\npub mod rounded_arithmetic;\n", encoding="utf-8")
        shutil.copyfile(RUST / "rounded_arithmetic.rs", extension / "rounded_arithmetic.rs")
        expanded = extract("native_guards", "NativeGuards", extension, "extended")
        source, old_count, new_count = split_extension(original, expanded.read_text(encoding="utf-8"))
        if source != (SOURCES / "RoundedArithmetic.lean").read_text(encoding="utf-8"):
            raise ValueError("fresh arithmetic extraction differs from the reviewed snapshot")
        (build / "RoundedArithmetic.lean").write_text(source, encoding="utf-8")
        report["extraction"] = {"old_blocks_unchanged": old_count, "new_blocks": new_count,
                                "snapshot_matches": True}
        audit_module("NativeGuards", [], fresh=False)
        for path in DEPENDENCIES:
            shutil.copyfile(path, build / path.name)
            audit_module(path.stem, [], fresh=False)
        audit_module("RoundedArithmetic", [])
        source = (SOURCES / (PROOF + ".lean")).read_text(encoding="utf-8")
        if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(TARGETS):
            raise ValueError("unexpected registered proof inventory")
        (build / (PROOF + ".lean")).write_text(source, encoding="utf-8")
        names = ["AxiomADResearch." + PROOF + "." + n for n in TARGETS]
        text = audit_module(PROOF, names)
        premises = {row["theorem"]: row["premises"] for row in
                    (json.loads(line.split("PREMISES: ", 1)[1]) for line in text.splitlines() if "PREMISES: " in line)}
        for name in names:
            if name.endswith("_words_spec") and premises.get(name) != []:
                raise ValueError(f"public theorem has an extra premise: {name}")
        observed = locked_contracts(report["modules"])
        report["contract_fingerprints"] = observed
        if args.bootstrap_lock:
            if LOCK.exists():
                raise ValueError("refusing to overwrite an existing lock")
            write(LOCK, observed)
        elif read(LOCK) != observed:
            raise ValueError("rounded arithmetic contract or dependency lock mismatch")
        if args.wide:
            audit_wide(out, build, extract, audit_module, report, original, args.bootstrap_wide_lock)
        if args.v4:
            audit_v4(out, build, extract, audit_module, report, original, args.bootstrap_v4_lock)
        if args.negation_graph:
            audit_graph(out, build, extract, audit_module, report, original, args.bootstrap_negation_graph_lock)
        report.update(status="passed", target_theorems=len(TARGETS),
                      new_declarations=sum(report["modules"][name]["declarations"] for name in ("RoundedArithmetic", PROOF)),
                      contract_lock_matches=True, unexpected_axioms=0)
        print("PASS: integer nearest-even primitive refinement; bounded sum alignment; no whole-group L4 promotion.", flush=True)
    finally:
        (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        print(f"Rounded arithmetic audit failed: {e}", file=sys.stderr)
        sys.exit(1)
