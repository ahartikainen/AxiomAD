#!/usr/bin/env python3
"""Ordered exact sum and its AD jet, audited after the base exact arithmetic.

Use run_exact_arithmetic.py --sum. The existing base and policy locks are
checked first. The extracted code must preserve every earlier declaration.
"""
import json
import re
import shutil

from native_integrity import ROOT, fingerprints, read, write
from run_wire_refinement import check_proof_closure, digest

SOURCES = ROOT / "research/verification/exact-sum"
EXACT = ROOT / "research/verification/exact-arithmetic"
RUST = ROOT / "research/runtime/rust/src"
LOCK = SOURCES / "contracts.lock.json"
TARGETS = {
    "NativeExactSumCalculus": ("model_derivative", "model_jvp", "model_partial", "model_hvp"),
    "NativeExactSumProof": (
        "prefix_functional", "prefix_failure_extend", "sum_words_policy", "prefix_value",
        "sum_words_complete", "decodedPrefix_sum", "decoded_real_sum", "jet_functional",
        "sum_jet_policy", "gradient_word_spec", "hvp_word_spec", "jet_policy_value",
        "sum_jet_complete",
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
    _, exact = split((EXACT / "ExactArithmetic.lean").read_text(encoding="utf-8"))
    if old.keys() & exact.keys():
        raise ValueError("overlapping base and exact arithmetic extraction")
    old.update(exact)
    new_header, new = split(combined)
    if header != new_header or any(new.get(k) != v for k, v in old.items()):
        raise ValueError("sum extraction modified an earlier declaration")
    extra = new.keys() - old.keys()
    if not extra or not all("exact_sum::" in k for k in extra):
        raise ValueError("unexpected sum extension declaration")
    head = header.replace("public import Aeneas", "public import ExactArithmetic")
    return (head + "\n" + "\n\n".join(v for k, v in new.items() if k in extra)
            + "\n\nend native_guards\n", len(old), len(extra))


def sum_contracts(modules):
    check_proof_closure(modules)
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + module,
                        "theorems": list(targets)} for module, targets in TARGETS.items()], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    sources = [RUST / (name + ".rs") for name in ("native_guards", "exact_arithmetic", "exact_sum")]
    sources += sorted(EXACT.glob("*.lean")) + sorted(SOURCES.glob("*.lean"))
    sources += [EXACT / "contracts.lock.json", EXACT / "policy-contracts.lock.json"]
    return {"schema_version": 1,
            "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def audit_sum(out, build, extract, audit_module, report, original, bootstrap=False):
    if (RUST / "lib.rs").read_text().count("pub mod exact_sum;") != 1:
        raise ValueError("public exact sum module binding missing")
    extension = out / "sum-extension"
    extension.mkdir()
    names = ("exact_arithmetic", "exact_sum")
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\n" + "".join(f"pub mod {n};\n" for n in names), encoding="utf-8")
    for name in names:
        shutil.copyfile(RUST / (name + ".rs"), extension / (name + ".rs"))
    expanded = extract("native_guards", "NativeGuards", extension, "exact-sum")
    source, old_count, new_count = split_combined(original, expanded.read_text(encoding="utf-8"))
    if source != (SOURCES / "ExactSum.lean").read_text(encoding="utf-8"):
        raise ValueError("fresh sum extraction differs from the reviewed snapshot")
    (build / "ExactSum.lean").write_text(source, encoding="utf-8")
    audit_module("ExactSum", [])
    logs = []
    for module, targets in TARGETS.items():
        source = (SOURCES / (module + ".lean")).read_text(encoding="utf-8")
        if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(targets):
            raise ValueError("unexpected exact sum theorem inventory")
        (build / (module + ".lean")).write_text(source, encoding="utf-8")
        logs.append(audit_module(module, ["AxiomADResearch." + module + "." + n for n in targets]))
    premises = {row["theorem"]: row["premises"] for row in
                (json.loads(line.split("PREMISES: ", 1)[1]) for line in "\n".join(logs).splitlines() if "PREMISES: " in line)}
    for name in ("sum_words_complete", "sum_jet_complete", "gradient_word_spec", "hvp_word_spec"):
        if premises.get("AxiomADResearch.NativeExactSumProof." + name) != []:
            raise ValueError(f"public exact sum theorem has an extra premise: {name}")
    observed = sum_contracts(report["modules"])
    if bootstrap:
        if LOCK.exists():
            raise ValueError("refusing to overwrite an existing sum lock")
        write(LOCK, observed)
    elif not LOCK.is_file() or read(LOCK) != observed:
        raise ValueError("sum contract or dependency lock mismatch")
    report["sum"] = {"status": "passed", "old_blocks_unchanged": old_count, "new_blocks": new_count,
                     "target_theorems": sum(map(len, TARGETS.values())), "contract_fingerprints": observed,
                     "whole_group_l4_promotions": 0}
    print("PASS: ordered raw-word exact sum and AD jet, no whole-group L4 promotion.", flush=True)
