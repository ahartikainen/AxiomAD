#!/usr/bin/env python3
"""Ordered exact bilinear dot product, audited after exact arithmetic and sum.

Use run_exact_arithmetic.py --sum --dot. All earlier extraction blocks and
reviewed dependency locks must remain unchanged.
"""
import json
import re
import shutil

from native_integrity import ROOT, fingerprints, read, write
from run_wire_refinement import check_proof_closure, digest

SOURCES = ROOT / "research/verification/exact-dot"
EXACT = ROOT / "research/verification/exact-arithmetic"
SUM = ROOT / "research/verification/exact-sum"
RUST = ROOT / "research/runtime/rust/src"
LOCK = SOURCES / "contracts.lock.json"
TARGETS = {
    "NativeExactDotCalculus": (
        "model_derivative", "model_jvp", "model_partial_left", "model_partial_right",
        "model_hvp_left", "model_hvp_right",
    ),
    "NativeExactDotProof": (
        "step_functional", "prefix_functional", "prefix_failure_extend", "step_policy",
        "dot_jet_policy", "lane_value", "step_value", "prefix_value", "coord_functional",
        "coordinate_policy", "decoded_real_value", "decoded_real_tangent", "coordinate_value",
        "coordinate_complete", "dot_policy_value", "dot_jet_complete",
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
    for path in (EXACT / "ExactArithmetic.lean", SUM / "ExactSum.lean"):
        _, earlier = split(path.read_text(encoding="utf-8"))
        if old.keys() & earlier.keys():
            raise ValueError("overlapping earlier extraction declarations")
        old.update(earlier)
    new_header, new = split(combined)
    if header != new_header or any(new.get(k) != v for k, v in old.items()):
        raise ValueError("dot extraction modified an earlier declaration")
    extra = new.keys() - old.keys()
    if not extra or not all("exact_dot::" in k for k in extra):
        raise ValueError("unexpected dot extension declaration")
    head = header.replace("public import Aeneas", "public import ExactSum")
    return (head + "\n" + "\n\n".join(v for k, v in new.items() if k in extra)
            + "\n\nend native_guards\n", len(old), len(extra))


def dot_contracts(modules):
    check_proof_closure(modules)
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + module,
                        "theorems": list(targets)} for module, targets in TARGETS.items()], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    sources = [RUST / (name + ".rs") for name in ("native_guards", "exact_arithmetic", "exact_sum", "exact_dot")]
    for path in (EXACT, SUM, SOURCES):
        sources += sorted(path.glob("*.lean"))
    sources += [EXACT / "contracts.lock.json", EXACT / "policy-contracts.lock.json", SUM / "contracts.lock.json"]
    return {"schema_version": 1,
            "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def audit_dot(out, build, extract, audit_module, report, original, bootstrap=False):
    if (RUST / "lib.rs").read_text().count("pub mod exact_dot;") != 1:
        raise ValueError("public exact dot module binding missing")
    if report.get("sum", {}).get("status") != "passed":
        raise ValueError("dot audit requires successful exact sum audit")
    extension = out / "dot-extension"
    extension.mkdir()
    names = ("exact_arithmetic", "exact_sum", "exact_dot")
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\n" + "".join(f"pub mod {n};\n" for n in names), encoding="utf-8")
    for name in names:
        shutil.copyfile(RUST / (name + ".rs"), extension / (name + ".rs"))
    expanded = extract("native_guards", "NativeGuards", extension, "exact-dot")
    source, old_count, new_count = split_combined(original, expanded.read_text(encoding="utf-8"))
    if source != (SOURCES / "ExactDot.lean").read_text(encoding="utf-8"):
        raise ValueError("fresh dot extraction differs from the reviewed snapshot")
    (build / "ExactDot.lean").write_text(source, encoding="utf-8")
    audit_module("ExactDot", [])
    logs = []
    for module, targets in TARGETS.items():
        source = (SOURCES / (module + ".lean")).read_text(encoding="utf-8")
        if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(targets):
            raise ValueError("unexpected exact dot theorem inventory")
        (build / (module + ".lean")).write_text(source, encoding="utf-8")
        logs.append(audit_module(module, ["AxiomADResearch." + module + "." + n for n in targets]))
    premises = {row["theorem"]: row["premises"] for row in
                (json.loads(line.split("PREMISES: ", 1)[1]) for line in "\n".join(logs).splitlines() if "PREMISES: " in line)}
    for name in ("dot_jet_complete", "coordinate_complete"):
        if premises.get("AxiomADResearch.NativeExactDotProof." + name) != []:
            raise ValueError(f"public exact dot theorem has an extra premise: {name}")
    observed = dot_contracts(report["modules"])
    if bootstrap:
        if LOCK.exists():
            raise ValueError("refusing to overwrite an existing dot lock")
        write(LOCK, observed)
    elif not LOCK.is_file() or read(LOCK) != observed:
        raise ValueError("dot contract or dependency lock mismatch")
    report["dot"] = {"status": "passed", "old_blocks_unchanged": old_count, "new_blocks": new_count,
                     "target_theorems": sum(map(len, TARGETS.values())), "contract_fingerprints": observed,
                     "whole_group_l4_promotions": 0}
    print("PASS: ordered raw-word exact dot product and coordinate AD, no whole-group L4 promotion.", flush=True)
