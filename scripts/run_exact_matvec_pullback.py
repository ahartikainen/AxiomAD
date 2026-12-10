#!/usr/bin/env python3
"""Audit the fixed-seed exact matrix-vector VJP and HVP (rounds 111–112).

Use run_exact_arithmetic.py --sum --dot --matvec --pullback --matvec-hvp.
The HVP uses the same native two-word coordinate results as the VJP.
"""
import json
import re
import shutil

from native_integrity import ROOT, fingerprints, read, write
from run_wire_refinement import check_proof_closure, digest

VERIFY = ROOT / "research/verification"
RUST = ROOT / "research/runtime/rust/src"
BASE = (("exact-arithmetic", "ExactArithmetic"), ("exact-sum", "ExactSum"),
        ("exact-dot", "ExactDot"), ("exact-matvec", "ExactMatvec"))
PULLBACK = VERIFY / "exact-matvec-pullback"
HVP = VERIFY / "exact-matvec-hvp"
PULLBACK_LOCK = PULLBACK / "contracts.lock.json"
HVP_LOCK = HVP / "contracts.lock.json"
NATIVE = ("exact_arithmetic", "exact_sum", "exact_dot", "exact_matvec", "exact_matvec_pullback")
PULLBACK_TARGETS = {
    "NativeExactMatvecPullbackCalculus": (
        "objective_transpose", "objective_partial_x", "objective_partial_a", "adjoint_identity",
    ),
    "NativeExactMatvecPullbackProof": (
        "extent_spec", "column_index", "column_prefix_unique", "column_prefix_failure",
        "pullback_step_spec", "column_loop_spec", "column_functional", "column_policy",
        "matrix_functional", "matrix_policy", "column_prefix_value", "matrix_pair_value",
        "column_value_real", "column_tangent_real", "matrix_value_real", "matrix_tangent_real",
        "column_policy_value", "matrix_policy_value", "column_complete", "matrix_complete",
    ),
}
HVP_TARGETS = {
    "NativeExactMatvecHvpCalculus": (
        "partial_x_eq", "partial_a_eq", "objective_hvp_x", "objective_hvp_a", "hvp_symmetric",
    ),
    "NativeExactMatvecHvpProof": (
        "column_policy_hvp", "matrix_policy_hvp", "column_hvp_complete", "matrix_hvp_complete",
    ),
}


def split_combined(original, combined):
    def split(text):
        if text.count("\nend native_guards") != 1:
            raise ValueError("unexpected extraction namespace layout")
        blocks = re.split(r"\n(?=/-- \[native_guards::)", text.split("\nend native_guards")[0])
        mapping = {b.splitlines()[0]: b.strip() for b in blocks[1:]}
        if len(mapping) != len(blocks) - 1:
            raise ValueError("duplicate extraction declaration")
        return blocks[0], mapping

    header, old = split(original)
    for directory, module in BASE:
        _, earlier = split((VERIFY / directory / (module + ".lean")).read_text(encoding="utf-8"))
        if old.keys() & earlier.keys():
            raise ValueError("overlapping earlier extraction declarations")
        old.update(earlier)
    new_header, new = split(combined)
    if header != new_header or any(new.get(k) != v for k, v in old.items()):
        raise ValueError("pullback extraction modified an earlier declaration")
    extra = new.keys() - old.keys()
    if not extra or not all("exact_matvec_pullback::" in k for k in extra):
        raise ValueError("unexpected pullback extension declaration")
    head = header.replace("public import Aeneas", "public import ExactMatvec")
    return (head + "\n" + "\n\n".join(v for k, v in new.items() if k in extra)
            + "\n\nend native_guards\n", len(old), len(extra))


def contracts(modules, targets, hvp=False):
    check_proof_closure(modules)
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + module,
                        "theorems": list(names)} for module, names in targets.items()], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    sources = [RUST / (name + ".rs") for name in ("native_guards", *NATIVE)]
    for directory, _ in BASE:
        path = VERIFY / directory
        sources += sorted(path.glob("*.lean")) + [path / "contracts.lock.json"]
    sources += [VERIFY / "exact-arithmetic/policy-contracts.lock.json"]
    sources += sorted(PULLBACK.glob("*.lean"))
    if hvp:
        sources += [PULLBACK_LOCK] + sorted(HVP.glob("*.lean"))
    return {"schema_version": 1,
            "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def audit_targets(build, audit_module, directory, targets, public):
    logs = []
    for module, names in targets.items():
        source = (directory / (module + ".lean")).read_text(encoding="utf-8")
        if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(names):
            raise ValueError("unexpected theorem inventory: " + module)
        (build / (module + ".lean")).write_text(source, encoding="utf-8")
        logs.append(audit_module(module, ["AxiomADResearch." + module + "." + n for n in names]))
    premises = {row["theorem"]: row["premises"] for row in
                (json.loads(line.split("PREMISES: ", 1)[1]) for line in "\n".join(logs).splitlines()
                 if "PREMISES: " in line)}
    for name in public:
        if premises.get(name) != []:
            raise ValueError("public exact pullback/HVP theorem has an extra premise: " + name)


def check_lock(lock, observed, bootstrap):
    if bootstrap:
        if lock.exists():
            raise ValueError("refusing to overwrite an existing lock: " + str(lock))
        write(lock, observed)
    elif not lock.is_file() or read(lock) != observed:
        raise ValueError("contract or dependency lock mismatch: " + str(lock))


def audit_pullback(out, build, extract, audit_module, report, original, bootstrap=False):
    if (RUST / "lib.rs").read_text().count("pub mod exact_matvec_pullback;") != 1:
        raise ValueError("public exact pullback module binding missing")
    if report.get("matvec", {}).get("status") != "passed":
        raise ValueError("pullback audit requires successful exact matvec audit")
    extension = out / "matvec-pullback-extension"
    extension.mkdir()
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\n" + "".join(f"pub mod {n};\n" for n in NATIVE), encoding="utf-8")
    for name in NATIVE:
        shutil.copyfile(RUST / (name + ".rs"), extension / (name + ".rs"))
    expanded = extract("native_guards", "NativeGuards", extension, "exact-matvec-pullback")
    source, old_count, new_count = split_combined(original, expanded.read_text(encoding="utf-8"))
    if source != (PULLBACK / "ExactMatvecPullback.lean").read_text(encoding="utf-8"):
        raise ValueError("fresh pullback extraction differs from the reviewed snapshot")
    (build / "ExactMatvecPullback.lean").write_text(source, encoding="utf-8")
    audit_module("ExactMatvecPullback", [])
    audit_targets(build, audit_module, PULLBACK, PULLBACK_TARGETS,
                  ["AxiomADResearch.NativeExactMatvecPullbackProof." + n
                   for n in ("column_complete", "matrix_complete")])
    observed = contracts(report["modules"], PULLBACK_TARGETS)
    check_lock(PULLBACK_LOCK, observed, bootstrap)
    report["pullback"] = {"status": "passed", "old_blocks_unchanged": old_count, "new_blocks": new_count,
                          "target_theorems": sum(map(len, PULLBACK_TARGETS.values())),
                          "contract_fingerprints": observed, "whole_group_l4_promotions": 0}
    print("PASS: exact fixed-seed matrix-vector VJP coordinate refinement.", flush=True)


def audit_hvp(build, audit_module, report, bootstrap=False):
    if report.get("pullback", {}).get("status") != "passed":
        raise ValueError("HVP audit requires successful pullback audit")
    if contracts(report["modules"], PULLBACK_TARGETS) != read(PULLBACK_LOCK):
        raise ValueError("HVP dependency pullback lock mismatch")
    audit_targets(build, audit_module, HVP, HVP_TARGETS,
                  ["AxiomADResearch.NativeExactMatvecHvpProof." + n
                   for n in ("column_hvp_complete", "matrix_hvp_complete")])
    observed = contracts(report["modules"], HVP_TARGETS, hvp=True)
    check_lock(HVP_LOCK, observed, bootstrap)
    report["matvec_hvp"] = {"status": "passed", "target_theorems": sum(map(len, HVP_TARGETS.values())),
                            "contract_fingerprints": observed, "whole_group_l4_promotions": 0}
    print("PASS: exact fixed-seed matrix-vector HVP coordinate refinement.", flush=True)
