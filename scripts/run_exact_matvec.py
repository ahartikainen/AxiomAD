#!/usr/bin/env python3
"""Exact row-major matrix-vector output coordinate audit.

Use run_exact_arithmetic.py --sum --dot --matvec. All earlier extraction blocks and
reviewed dependency locks must remain unchanged.
"""
import json
import re
import shutil

from native_integrity import ROOT, fingerprints, read, write
from run_wire_refinement import check_proof_closure, digest

SOURCES = ROOT / "research/verification/exact-matvec"
DOT = ROOT / "research/verification/exact-dot"
EXACT = ROOT / "research/verification/exact-arithmetic"
SUM = ROOT / "research/verification/exact-sum"
RUST = ROOT / "research/runtime/rust/src"
LOCK = SOURCES / "contracts.lock.json"
TARGETS = {
    "NativeExactMatvecCalculus": ("model_row_derivative", "model_row_jvp"),
    "NativeExactMatvecProof": (
        "row_bounds", "row_offset_spec", "prefix_unique", "prefix_failure",
        "row_step_spec", "row_loop_spec", "row_functional", "row_policy",
        "prefix_value", "decoded_value", "decoded_tangent", "row_policy_value", "row_complete",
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
    for path in (EXACT / "ExactArithmetic.lean", SUM / "ExactSum.lean", DOT / "ExactDot.lean"):
        _, earlier = split(path.read_text(encoding="utf-8"))
        if old.keys() & earlier.keys():
            raise ValueError("overlapping earlier extraction declarations")
        old.update(earlier)
    new_header, new = split(combined)
    if header != new_header or any(new.get(k) != v for k, v in old.items()):
        raise ValueError("matvec extraction modified an earlier declaration")
    extra = new.keys() - old.keys()
    if not extra or not all("exact_matvec::" in k for k in extra):
        raise ValueError("unexpected matvec extension declaration")
    head = header.replace("public import Aeneas", "public import ExactDot")
    return (head + "\n" + "\n\n".join(v for k, v in new.items() if k in extra)
            + "\n\nend native_guards\n", len(old), len(extra))


def matvec_contracts(modules):
    check_proof_closure(modules)
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + module,
                        "theorems": list(targets)} for module, targets in TARGETS.items()], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    sources = [RUST / (name + ".rs") for name in ("native_guards", "exact_arithmetic", "exact_sum", "exact_dot", "exact_matvec")]
    for path in (EXACT, SUM, DOT, SOURCES):
        sources += sorted(path.glob("*.lean"))
    sources += [EXACT / "contracts.lock.json", EXACT / "policy-contracts.lock.json", SUM / "contracts.lock.json", DOT / "contracts.lock.json"]
    return {"schema_version": 1,
            "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def audit_matvec(out, build, extract, audit_module, report, original, bootstrap=False):
    if (RUST / "lib.rs").read_text().count("pub mod exact_matvec;") != 1:
        raise ValueError("public exact matvec module binding missing")
    if report.get("dot", {}).get("status") != "passed":
        raise ValueError("matvec audit requires successful exact dot audit")
    extension = out / "matvec-extension"
    extension.mkdir()
    names = ("exact_arithmetic", "exact_sum", "exact_dot", "exact_matvec")
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\n" + "".join(f"pub mod {n};\n" for n in names), encoding="utf-8")
    for name in names:
        shutil.copyfile(RUST / (name + ".rs"), extension / (name + ".rs"))
    expanded = extract("native_guards", "NativeGuards", extension, "exact-matvec")
    source, old_count, new_count = split_combined(original, expanded.read_text(encoding="utf-8"))
    if source != (SOURCES / "ExactMatvec.lean").read_text(encoding="utf-8"):
        raise ValueError("fresh matvec extraction differs from the reviewed snapshot")
    (build / "ExactMatvec.lean").write_text(source, encoding="utf-8")
    audit_module("ExactMatvec", [])
    logs = []
    for module, targets in TARGETS.items():
        source = (SOURCES / (module + ".lean")).read_text(encoding="utf-8")
        if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(targets):
            raise ValueError("unexpected exact matvec theorem inventory")
        (build / (module + ".lean")).write_text(source, encoding="utf-8")
        logs.append(audit_module(module, ["AxiomADResearch." + module + "." + n for n in targets]))
    premises = {row["theorem"]: row["premises"] for row in
                (json.loads(line.split("PREMISES: ", 1)[1]) for line in "\n".join(logs).splitlines() if "PREMISES: " in line)}
    for name in ("row_complete",):
        if premises.get("AxiomADResearch.NativeExactMatvecProof." + name) != []:
            raise ValueError(f"public exact matvec theorem has an extra premise: {name}")
    observed = matvec_contracts(report["modules"])
    if bootstrap:
        if LOCK.exists():
            raise ValueError("refusing to overwrite an existing matvec lock")
        write(LOCK, observed)
    elif not LOCK.is_file() or read(LOCK) != observed:
        raise ValueError("matvec contract or dependency lock mismatch")
    report["matvec"] = {"status": "passed", "old_blocks_unchanged": old_count, "new_blocks": new_count,
                     "target_theorems": sum(map(len, TARGETS.values())), "contract_fingerprints": observed,
                     "whole_group_l4_promotions": 0}
    print("PASS: row-major exact matrix-vector output coordinate and JVP, no whole-group L4 promotion.", flush=True)
