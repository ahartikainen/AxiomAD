#!/usr/bin/env python3
"""Fresh, focused audit of the candidate-free exact raw-word local arithmetic APIs.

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
SOURCES = VERIFY / "exact-arithmetic"
RUST = ROOT / "research/runtime/rust/src"
LOCK = SOURCES / "contracts.lock.json"
BASE_PROOFS = ("NativeExactArithmeticProof", "NativeExactArithmeticCalculus", "NativeExactArithmeticAdmission")
POLICY_PROOF = "NativeExactArithmeticPolicyUnique"
POLICY_LOCK = SOURCES / "policy-contracts.lock.json"
PROOFS = (*BASE_PROOFS, POLICY_PROOF)
TARGETS = {
    'NativeExactArithmeticProof': (
        'ratioAt_strictMono',
        'ratio_loop_spec',
        'exact_ratio_word_spec',
        'unit_pos',
        'signedRat_mul',
        'signedRat_div',
        'partValue_eq',
        'decode_parts',
        'decode_wordValue',
        'ratio_decode',
        'ratio_decode_spec',
        'negate_decode',
        'exact_add_spec',
        'exact_sub_spec',
        'exact_mul_spec',
        'exact_div_spec',
        'decode_one',
        'decode_minus_one',
        'decode_two',
        'decode_zero',
        'known_primitive',
        'exact_add_jet_spec',
        'exact_sub_jet_spec',
        'exact_mul_jet_spec',
        'exact_square_jet_spec',
        'exact_reciprocal_jet_spec',
        'exact_div_jet_spec',
    ),
    'NativeExactArithmeticCalculus': (
        'line_derivative',
        'add_calculus',
        'sub_calculus',
        'mul_calculus',
        'square_calculus',
        'reciprocal_calculus',
        'div_calculus',
        'binary_compose',
        'unary_compose',
        'exact_add_refinement',
        'exact_sub_refinement',
        'exact_mul_refinement',
        'exact_square_refinement',
        'exact_reciprocal_refinement',
        'exact_div_refinement',
    ),
    'NativeExactArithmeticAdmission': (
        'exact_mul_policy',
        'exact_div_policy',
        'aligned_policy_spec',
        'sum_policy_spec',
        'exact_add_policy',
        'exact_sub_policy',
        'option_spec_bind',
        'square_policy_spec',
        'square_full_refinement',
        'negate_spec_bind',
        'add_policy_spec',
        'add_full_refinement',
        'sub_policy_spec',
        'sub_full_refinement',
        'mul_policy_spec',
        'mul_full_refinement',
        'reciprocal_policy_spec',
        'reciprocal_full_refinement',
        'div_policy_spec',
        'div_full_refinement',
    ),
    POLICY_PROOF: (
        'parts_functional',
        'ratio_functional',
        'coefficient_rejection_conflict',
        'coefficient_functional',
        'aligned_functional',
        'sum_functional',
        'pair_functional',
        'mul_functional',
        'div_functional',
        'add_functional',
        'sub_functional',
        'rbind_functional',
        'negbind_functional',
        'return_functional',
        'square_jet_functional',
        'add_jet_functional',
        'sub_jet_functional',
        'mul_jet_functional',
        'reciprocal_jet_functional',
        'div_jet_functional',
        'result_policy_iff',
        'policy_exists_unique',
        'rejection_iff',
        'complete_policy_refinement',
        'add_primitive_complete',
        'sub_primitive_complete',
        'mul_primitive_complete',
        'div_primitive_complete',
        'add_complete_refinement',
        'sub_complete_refinement',
        'mul_complete_refinement',
        'square_complete_refinement',
        'reciprocal_complete_refinement',
        'div_complete_refinement',
    ),
}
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
    if not nm.keys()-om.keys() or not all("exact_arithmetic" in k for k in nm.keys()-om.keys()):
        raise ValueError("unexpected generated extension declarations")
    head = nb[0].replace("public import Aeneas", "public import NativeGuards")
    return (head + "\n" + "\n".join(x for x in nb[1:] if x.splitlines()[0] not in om)
            + "\nend native_guards\n"), len(om), len(nm)-len(om)



def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("mathlib", "aeneas", "nightly", "output"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--timeout", type=int, default=300)
    p.add_argument("--memory-mib", type=int, default=8192)
    p.add_argument("--bootstrap-lock", action="store_true", help="Create a new lock only; never overwrite")
    p.add_argument("--bootstrap-policy-lock", action="store_true",
                   help="Create the missing round-92 policy lock after checking the round-91 lock; never overwrite")
    p.add_argument("--extended", action="store_true", help="Audit the exact sqrt and FMA local jets")
    p.add_argument("--bootstrap-extended-lock", action="store_true", help="Create the missing extension lock; never overwrite")
    p.add_argument("--sum", action="store_true", help="Audit the exact ordered sum and AD jet")
    p.add_argument("--bootstrap-sum-lock", action="store_true", help="Create the missing sum lock; never overwrite")
    p.add_argument("--dot", action="store_true", help="Audit the exact ordered dot product and coordinate AD")
    p.add_argument("--bootstrap-dot-lock", action="store_true", help="Create the missing dot lock; never overwrite")
    p.add_argument("--matvec", action="store_true", help="Audit the exact matrix-vector output coordinate and JVP")
    p.add_argument("--bootstrap-matvec-lock", action="store_true", help="Create the missing matvec lock; never overwrite")
    p.add_argument("--pullback", action="store_true", help="Audit fixed-seed exact matrix-vector pullback coordinates")
    p.add_argument("--bootstrap-pullback-lock", action="store_true", help="Create the missing pullback lock; never overwrite")
    p.add_argument("--matvec-hvp", action="store_true", help="Audit fixed-seed exact matrix-vector HVP coordinates")
    p.add_argument("--bootstrap-matvec-hvp-lock", action="store_true", help="Create the missing matvec HVP lock; never overwrite")
    for flag, description in (("matvec-all", "atomic whole-array fixed-seed AD"),
                              ("matvec-graph", "two-row arithmetic composition"),
                              ("matvec-dynamic", "active-seed directional pullback"),
                              ("matvec-active-all", "atomic active-seed matrix-vector AD"),
                              ("ssa-forward", "exact chronological scalar SSA value and JVP"),
                              ("ssa-reverse", "exact shared reverse recurrence"),
                              ("ssa-seeds", "exact real adjoint curve correspondence"),
                              ("ssa-transpose", "real chronological SSA transpose identity"),
                              ("ssa-classical", "classical exact scalar SSA gradient and HVP"),
                              ("matvec-ssa-wrapper", "exact matrix SSA wrapper policy"),
                              ("matvec-ssa-classical", "classical exact integrated matrix SSA AD")):
        p.add_argument("--" + flag, action="store_true", help="Audit " + description)
        p.add_argument("--bootstrap-" + flag + "-lock", action="store_true",
                       help="Create the missing lock; never overwrite")
    p.add_argument("--ssa-extended-extraction", action="store_true",
                   help="Check the experimental nine-operator SSA extraction")
    p.add_argument("--ssa-extended-edges", action="store_true", help="Audit the ordered unary/binary/ternary edge policy")
    p.add_argument("--bootstrap-ssa-extended-edges-lock", action="store_true", help="Create the missing extended edge lock; never overwrite")
    p.add_argument("--ssa-extended-native", action="store_true", help="Audit the extended native SSA admission policy")
    p.add_argument("--bootstrap-ssa-extended-native-lock", action="store_true", help="Create the missing extended native lock; never overwrite")
    p.add_argument("--ssa-extended-calculus", action="store_true", help="Audit independent extended SSA calculus")
    p.add_argument("--bootstrap-ssa-extended-calculus-lock", action="store_true", help="Create the missing extended calculus lock; never overwrite")
    p.add_argument("--ssa-extended-classical", action="store_true", help="Audit complete classical nine-operator exact scalar SSA AD")
    p.add_argument("--bootstrap-ssa-extended-classical-lock", action="store_true", help="Create the missing extended classical lock; never overwrite")
    p.add_argument("--matvec-ssa-extended", action="store_true", help="Audit nine-operator matrix wrapper policy")
    p.add_argument("--bootstrap-matvec-ssa-extended-lock", action="store_true")
    p.add_argument("--matvec-ssa-extended-classical", action="store_true", help="Audit complete classical nine-operator matrix SSA AD")
    p.add_argument("--bootstrap-matvec-ssa-extended-classical-lock", action="store_true",
                   help="Create the missing extended matrix classical lock; never overwrite")
    p.add_argument("--rounded-ssa", action="store_true", help="Check rounded SSA extraction and independent interval calculus")
    p.add_argument("--bootstrap-rounded-ssa-lock", action="store_true")
    args = p.parse_args()
    for name, parent in (("matvec_all", "matvec_hvp"), ("matvec_graph", "matvec_all"),
                         ("matvec_dynamic", "matvec_graph"), ("matvec_active_all", "matvec_dynamic"),
                         ("ssa_forward", "matvec_active_all"), ("ssa_reverse", "ssa_forward"),
                         ("ssa_seeds", "ssa_reverse"), ("ssa_transpose", "ssa_seeds"),
                         ("ssa_classical", "ssa_transpose"),
                         ("matvec_ssa_wrapper", "ssa_seeds"),
                         ("matvec_ssa_classical", "matvec_ssa_wrapper")):
        if getattr(args, name) and not getattr(args, parent):
            p.error(f"--{name.replace('_', '-')} requires --{parent.replace('_', '-')}")
        if getattr(args, "bootstrap_" + name + "_lock") and not getattr(args, name):
            p.error(f"bootstrap lock requires --{name.replace('_', '-')}")
    if args.matvec_ssa_extended and not (args.matvec_ssa_classical and args.ssa_extended_classical):
        p.error("--matvec-ssa-extended requires both classical SSA branches")
    if args.matvec_ssa_extended_classical and not args.matvec_ssa_extended:
        p.error("--matvec-ssa-extended-classical requires --matvec-ssa-extended")
    if args.bootstrap_matvec_ssa_extended_classical_lock and not args.matvec_ssa_extended_classical:
        p.error("--bootstrap-matvec-ssa-extended-classical-lock requires --matvec-ssa-extended-classical")
    if args.rounded_ssa and not args.matvec_ssa_extended:
        p.error("--rounded-ssa requires --matvec-ssa-extended")
    if args.bootstrap_matvec_ssa_extended_lock and not args.matvec_ssa_extended:
        p.error("--bootstrap-matvec-ssa-extended-lock requires --matvec-ssa-extended")
    if args.bootstrap_rounded_ssa_lock and not args.rounded_ssa:
        p.error("--bootstrap-rounded-ssa-lock requires --rounded-ssa")
    if args.ssa_extended_extraction and not (args.ssa_forward and args.extended):
        p.error("--ssa-extended-extraction requires --ssa-forward and --extended")
    if args.ssa_extended_edges and not (args.ssa_extended_extraction and args.ssa_reverse):
        p.error("--ssa-extended-edges requires --ssa-extended-extraction and --ssa-reverse")
    if args.bootstrap_ssa_extended_edges_lock and not args.ssa_extended_edges:
        p.error("--bootstrap-ssa-extended-edges-lock requires --ssa-extended-edges")
    if args.ssa_extended_native and not args.ssa_extended_edges:
        p.error("--ssa-extended-native requires --ssa-extended-edges")
    if args.bootstrap_ssa_extended_native_lock and not args.ssa_extended_native:
        p.error("--bootstrap-ssa-extended-native-lock requires --ssa-extended-native")
    if args.ssa_extended_calculus and not (args.ssa_extended_native and args.ssa_transpose):
        p.error("--ssa-extended-calculus requires --ssa-extended-native and --ssa-transpose")
    if args.bootstrap_ssa_extended_calculus_lock and not args.ssa_extended_calculus:
        p.error("--bootstrap-ssa-extended-calculus-lock requires --ssa-extended-calculus")
    if args.ssa_extended_classical and not args.ssa_extended_calculus:
        p.error("--ssa-extended-classical requires --ssa-extended-calculus")
    if args.bootstrap_ssa_extended_classical_lock and not args.ssa_extended_classical:
        p.error("--bootstrap-ssa-extended-classical-lock requires --ssa-extended-classical")
    if args.matvec_ssa_classical and not args.ssa_classical:
        p.error("--matvec-ssa-classical requires --ssa-classical")
    if args.matvec_hvp and not args.pullback:
        p.error("--matvec-hvp requires --pullback")
    if args.pullback and not args.matvec:
        p.error("--pullback requires --matvec")
    if args.bootstrap_pullback_lock and not args.pullback:
        p.error("--bootstrap-pullback-lock requires --pullback")
    if args.bootstrap_matvec_hvp_lock and not args.matvec_hvp:
        p.error("--bootstrap-matvec-hvp-lock requires --matvec-hvp")
    if args.matvec and not args.dot:
        p.error("--matvec requires --dot")
    if args.bootstrap_matvec_lock and not args.matvec:
        p.error("--bootstrap-matvec-lock requires --matvec")
    if args.dot and not args.sum:
        p.error("--dot requires --sum")
    if args.bootstrap_dot_lock and not args.dot:
        p.error("--bootstrap-dot-lock requires --dot")
    if args.bootstrap_sum_lock and not args.sum:
        p.error("--bootstrap-sum-lock requires --sum")
    if args.bootstrap_extended_lock and not args.extended:
        p.error("--bootstrap-extended-lock requires --extended")
    if args.timeout <= 0 or args.memory_mib <= 0:
        p.error("timeout and memory must be positive")
    if args.bootstrap_lock and not args.bootstrap_policy_lock:
        p.error("creating both missing locks requires --bootstrap-policy-lock")
    if args.bootstrap_policy_lock and POLICY_LOCK.exists():
        p.error("refusing to overwrite an existing policy lock")
    if not args.bootstrap_policy_lock and not POLICY_LOCK.is_file():
        p.error("missing reviewed exact arithmetic policy lock")
    if args.bootstrap_lock and LOCK.exists():
        p.error("refusing to overwrite an existing lock")
    if not args.bootstrap_lock and not LOCK.is_file():
        p.error("missing reviewed exact arithmetic lock")
    check_scope(read(SCOPE)["files"], source_scope())
    if (RUST / "lib.rs").read_text().count("pub mod exact_arithmetic;") != 1:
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
    report = {"status": "incomplete", "scope": "exact-only local raw binary64 arithmetic jets",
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
            source = re.sub(r"(?m)^public import (Aeneas|NativeGuards|ExactArithmetic|ExactSum|ExactDot|ExactMatvec|ExactMatvecPullback|ExactMatvecAll|ExactMatvecGraph|ExactMatvecDynamic|ExactMatvecActiveAll|ExactSsa|ExactMatvecSsa|ExactExtendedArithmetic|ExactSsaExtended|ExactMatvecSsaExtended)$", r"public import \1\npublic import ResearchAudit\npublic import NativeIntegrity", source, count=1)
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
            "\nextern crate self as native_guards;\npub mod exact_arithmetic;\n", encoding="utf-8")
        shutil.copyfile(RUST / "exact_arithmetic.rs", extension / "exact_arithmetic.rs")
        expanded = extract("native_guards", "NativeGuards", extension, "extended")
        source, old_count, new_count = split_extension(original, expanded.read_text(encoding="utf-8"))
        if source != (SOURCES / "ExactArithmetic.lean").read_text(encoding="utf-8"):
            raise ValueError("fresh arithmetic extraction differs from the reviewed snapshot")
        (build / "ExactArithmetic.lean").write_text(source, encoding="utf-8")
        report["extraction"] = {"old_blocks_unchanged": old_count, "new_blocks": new_count,
                                "snapshot_matches": True}
        audit_module("NativeGuards", [], fresh=False)
        for path in DEPENDENCIES:
            shutil.copyfile(path, build / path.name)
            audit_module(path.stem, [], fresh=False)
        audit_module("ExactArithmetic", [])
        logs = []
        for proof in PROOFS:
            source = (SOURCES / (proof + ".lean")).read_text(encoding="utf-8")
            if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(TARGETS[proof]):
                raise ValueError("unexpected registered proof inventory")
            (build / (proof + ".lean")).write_text(source, encoding="utf-8")
            logs.append(audit_module(proof, ["AxiomADResearch." + proof + "." + n for n in TARGETS[proof]]))
        text = "\n".join(logs)
        check_proof_closure(report["modules"])
        premises = {row["theorem"]: row["premises"] for row in
                    (json.loads(line.split("PREMISES: ", 1)[1]) for line in text.splitlines() if "PREMISES: " in line)}
        for proof in PROOFS:
            for name in TARGETS[proof]:
                if (name.endswith("_refinement") or name.endswith("_primitive_complete")) and name != "complete_policy_refinement" and premises.get("AxiomADResearch." + proof + "." + name) != []:
                    raise ValueError(f"public theorem has an extra premise: {name}")
        rows = {r["name"]: dict(r, module=name + ".lean") for name, m in report["modules"].items()
                for r in m["kernel_declarations"]}
        reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + proof,
                            "theorems": list(TARGETS[proof])} for proof in PROOFS], "algorithms": []}
        fps = fingerprints(rows, reg, full=True)
        sources = [RUST / "native_guards.rs", RUST / "exact_arithmetic.rs", SOURCES / "ExactArithmetic.lean", *DEPENDENCIES]
        observed = {"schema_version": 1,
                    "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
                    "contracts": {n: v["sha256"] for n, v in fps.items()
                                  if not n.startswith("AxiomADResearch." + POLICY_PROOF + ".")}}
        policy_observed = {"schema_version": 1,
                           "round91_lock_sha256": digest(LOCK.read_bytes()) if LOCK.exists() else None,
                           "contracts": {n: v["sha256"] for n, v in fps.items()
                                         if n.startswith("AxiomADResearch." + POLICY_PROOF + ".")}}
        report["contract_fingerprints"] = observed
        if not args.bootstrap_lock and read(LOCK) != observed:
            raise ValueError("exact arithmetic contract or dependency lock mismatch")
        if args.bootstrap_lock:
            # Write only after the requested checks have all completed.
            if LOCK.exists():
                raise ValueError("refusing to overwrite an existing lock")
            write(LOCK, observed)
        policy_observed["round91_lock_sha256"] = digest(LOCK.read_bytes())
        report["policy_contract_fingerprints"] = policy_observed
        if args.bootstrap_policy_lock:
            if POLICY_LOCK.exists():
                raise ValueError("refusing to overwrite an existing policy lock")
            write(POLICY_LOCK, policy_observed)
        elif read(POLICY_LOCK) != policy_observed:
            raise ValueError("exact arithmetic policy lock mismatch")
        report["contract_lock_matches"] = True
        report["policy_contract_lock_matches"] = True
        if args.extended:
            from run_exact_extended_arithmetic import audit_extended
            audit_extended(out, build, extract, audit_module, report, original, args.bootstrap_extended_lock)
        if args.sum:
            from run_exact_sum import audit_sum
            audit_sum(out, build, extract, audit_module, report, original, args.bootstrap_sum_lock)
        if args.dot:
            from run_exact_dot import audit_dot
            audit_dot(out, build, extract, audit_module, report, original, args.bootstrap_dot_lock)
        if args.matvec:
            from run_exact_matvec import audit_matvec
            audit_matvec(out, build, extract, audit_module, report, original, args.bootstrap_matvec_lock)
        if args.pullback:
            from run_exact_matvec_pullback import audit_pullback
            audit_pullback(out, build, extract, audit_module, report, original, args.bootstrap_pullback_lock)
        if args.matvec_hvp:
            from run_exact_matvec_pullback import audit_hvp
            audit_hvp(build, audit_module, report, args.bootstrap_matvec_hvp_lock)
        if args.matvec_all:
            from run_exact_matvec_composition import audit_composition
            names = ("matvec_all", "matvec_graph", "matvec_dynamic")
            through = sum(getattr(args, name) for name in names)
            bootstrap = tuple(name for name in names if getattr(args, "bootstrap_" + name + "_lock"))
            audit_composition(out, build, extract, audit_module, report, original, through, bootstrap)
        if args.matvec_active_all:
            from run_exact_ssa import audit_ssa
            names = ("matvec_active_all", "ssa_forward")
            through = sum(getattr(args, name) for name in names)
            bootstrap = tuple(name for name in names if getattr(args, "bootstrap_" + name + "_lock"))
            audit_ssa(out, build, extract, audit_module, report, original, through, bootstrap)
        if args.ssa_reverse:
            from run_exact_ssa_post import audit_ssa_post
            names = ("ssa_reverse", "ssa_seeds", "ssa_transpose", "ssa_classical")
            through = sum(getattr(args, name) for name in names)
            bootstrap = tuple(name for name in names if getattr(args, "bootstrap_" + name + "_lock"))
            audit_ssa_post(build, audit_module, report, through, bootstrap)
        if args.matvec_ssa_wrapper:
            from run_exact_ssa_post import audit_matvec_ssa_wrapper
            audit_matvec_ssa_wrapper(build, audit_module, report, args.bootstrap_matvec_ssa_wrapper_lock)
        if args.matvec_ssa_classical:
            from run_exact_matvec_ssa_classical import audit_matvec_ssa_classical
            audit_matvec_ssa_classical(build, audit_module, report, args.bootstrap_matvec_ssa_classical_lock)
        if args.ssa_extended_extraction:
            from run_exact_ssa_extended import check_extraction
            source, old_count, new_count = check_extraction(out, extract, original)
            # The wrapper extraction is reviewed but its generated module is
            # not compiled unless a later proof requires it.
            if "ExactMatvecSsa" not in report["modules"]:
                shutil.copyfile(VERIFY / "exact-matvec-ssa/ExactMatvecSsa.lean", build / "ExactMatvecSsa.lean")
                audit_module("ExactMatvecSsa", [])
            (build / "ExactSsaExtended.lean").write_text(source, encoding="utf-8")
            audit_module("ExactSsaExtended", [])
            report["ssa_extended_extraction"] = {"status": "extraction_only", "old_blocks_unchanged": old_count,
                                                 "new_blocks": new_count, "whole_group_l4_promotions": 0}
        if args.ssa_extended_edges:
            from run_exact_ssa_extended import audit_edges
            audit_edges(build, audit_module, report, args.bootstrap_ssa_extended_edges_lock)
        if args.ssa_extended_native:
            from run_exact_ssa_extended_native import audit_native
            audit_native(build, audit_module, report, args.bootstrap_ssa_extended_native_lock)
        if args.ssa_extended_calculus:
            from run_exact_ssa_extended_calculus import audit_calculus
            audit_calculus(build, audit_module, report, args.bootstrap_ssa_extended_calculus_lock)
        if args.ssa_extended_classical:
            from run_exact_ssa_extended_classical import audit_classical
            audit_classical(build, audit_module, report, args.bootstrap_ssa_extended_classical_lock)
        if args.matvec_ssa_extended:
            from run_rounded_ssa import check_extraction, audit_new
            reviewed = check_extraction(out, extract, original, args.rounded_ssa)
            audit_new(build, audit_module, report, reviewed, args.rounded_ssa,
                      args.bootstrap_matvec_ssa_extended_lock, args.bootstrap_rounded_ssa_lock)
        if args.matvec_ssa_extended_classical:
            from run_exact_matvec_ssa_extended_classical import audit_classical
            audit_classical(build, audit_module, report, args.bootstrap_matvec_ssa_extended_classical_lock)
        report.update(status="passed", exact_local_paths=6, target_theorems=sum(map(len, TARGETS.values())),
                      new_declarations=sum(report["modules"][name]["declarations"] for name in ("ExactArithmetic", *PROOFS)),
                      public_theorem_extra_premises=0, unexpected_axioms=0,
                      complete_bounded_exact_policy_paths=6,
                      complete_bounded_exact_policy_primitives=4)
        print("PASS: exact local arithmetic; total unique bounded admission policy, zero error on acceptance; no general rounded or whole-group admission claim.", flush=True)
    finally:
        (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        print(f"Exact arithmetic audit failed: {e}", file=sys.stderr)
        sys.exit(1)
