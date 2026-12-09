#!/usr/bin/env python3
"""Extension of the exact arithmetic audit for the local sqrt and FMA jets.

Run through run_exact_arithmetic.py --extended. The base exact locks are
checked first. The same fresh extraction checks the rounded dependency,
then the extension. Never update an existing lock in an ordinary run.
"""
from pathlib import Path
import json
import re
import shutil

from native_integrity import ROOT, fingerprints, read, write
from run_wire_refinement import check_proof_closure, digest
import run_rounded_arithmetic as rounded

SOURCES = ROOT / "research/verification/exact-extended-arithmetic"
RUST = ROOT / "research/runtime/rust/src"
EXACT = ROOT / "research/verification/exact-arithmetic"
LOCK = SOURCES / "contracts.lock.json"
TARGETS = {
    "NativeExactExtendedProof": (
        "positive_decode", "exact_positive_sqrt_spec", "exact_sqrt_jet_spec",
        "sqrt_calculus", "exact_sqrt_refinement", "exact_fma_jet_spec",
        "fma_calculus", "exact_fma_refinement",
    ),
    "NativeExactExtendedPolicy": (
        "nearestExtended_not_lt", "nearestExtended_unique", "nearest_functional",
        "sqrt_word_functional", "root_policy_spec", "root_functional",
        "sqrt_jet_policy_spec", "sqrt_jet_functional", "fma_jet_policy_spec",
        "fma_jet_functional", "root_complete_refinement",
        "sqrt_complete_refinement", "fma_complete_refinement",
    ),
}


def split_combined(original, combined):
    """Check every earlier block, then return the new extraction only."""
    def split(text):
        if text.count("\nend native_guards") != 1:
            raise ValueError("unexpected extraction namespace layout")
        blocks = re.split(r"\n(?=/-- \[native_guards::)", text.split("\nend native_guards")[0])
        mapping = {b.splitlines()[0]: b.strip() for b in blocks[1:]}
        if len(mapping) != len(blocks) - 1:
            raise ValueError("duplicate extraction declaration")
        return blocks, mapping

    base, old = split(original)
    blocks, new = split(combined)
    if blocks[0] != base[0]:
        raise ValueError("extraction header changed")
    for path in (EXACT / "ExactArithmetic.lean", rounded.SOURCES / "RoundedArithmetic.lean"):
        _, dependency = split(path.read_text(encoding="utf-8"))
        if old.keys() & dependency.keys():
            raise ValueError("overlapping extraction declarations")
        old.update(dependency)
    if any(new.get(k) != v for k, v in old.items()):
        raise ValueError("combined extraction modified an earlier declaration")
    extra = new.keys() - old.keys()
    if not extra or not all("exact_extended_arithmetic" in k for k in extra):
        raise ValueError("unexpected combined extension declaration")
    header = blocks[0].replace("public import Aeneas", "public import ExactArithmetic\npublic import RoundedArithmetic")
    return (header + "\n" + "\n".join(b for b in blocks[1:] if b.splitlines()[0] in extra)
            + "\nend native_guards\n"), len(old), len(extra)


def extended_contracts(modules):
    check_proof_closure(modules)
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + module,
                        "theorems": list(targets)} for module, targets in TARGETS.items()], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    sources = [RUST / (name + ".rs") for name in ("native_guards", "exact_arithmetic", "rounded_arithmetic", "exact_extended_arithmetic")]
    sources += sorted(EXACT.glob("*.lean")) + sorted(rounded.SOURCES.glob("*.lean"))
    sources += sorted(SOURCES.glob("*.lean")) + list(rounded.DEPENDENCIES)
    sources += [EXACT / "contracts.lock.json", EXACT / "policy-contracts.lock.json", rounded.LOCK]
    return {"schema_version": 1,
            "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def check_complete_premises(text):
    premises = {row["theorem"]: row["premises"] for row in
                (json.loads(line.split("PREMISES: ", 1)[1]) for line in text.splitlines() if "PREMISES: " in line)}
    for name in ("root_complete_refinement", "sqrt_complete_refinement", "fma_complete_refinement"):
        if premises.get("AxiomADResearch.NativeExactExtendedPolicy." + name) != []:
            raise ValueError(f"public completion theorem has an extra premise: {name}")


def audit_extended(out, build, extract, audit_module, report, original, bootstrap=False):
    if (RUST / "lib.rs").read_text().count("pub mod exact_extended_arithmetic;") != 1:
        raise ValueError("public exact extension module binding missing")
    extension = out / "sqrt-fma-extension"
    extension.mkdir()
    names = ("exact_arithmetic", "rounded_arithmetic", "exact_extended_arithmetic")
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\n" + "".join(f"pub mod {n};\n" for n in names), encoding="utf-8")
    for name in names:
        shutil.copyfile(RUST / (name + ".rs"), extension / (name + ".rs"))
    expanded = extract("native_guards", "NativeGuards", extension, "sqrt-fma-extended")
    source, old_count, new_count = split_combined(original, expanded.read_text(encoding="utf-8"))
    if source != (SOURCES / "ExactExtendedArithmetic.lean").read_text(encoding="utf-8"):
        raise ValueError("fresh sqrt/FMA extraction differs from the reviewed snapshot")
    # The combined extraction has checked every declaration of both snapshots.
    # Recompile and audit the rounded dependency before using its theorem.
    for name in ("RoundedArithmetic", rounded.PROOF):
        shutil.copyfile(rounded.SOURCES / (name + ".lean"), build / (name + ".lean"))
        targets = [] if name == "RoundedArithmetic" else ["AxiomADResearch." + name + "." + n for n in rounded.TARGETS]
        audit_module(name, targets)
    if rounded.locked_contracts(report["modules"]) != read(rounded.LOCK):
        raise ValueError("rounded dependency lock mismatch")
    (build / "ExactExtendedArithmetic.lean").write_text(source, encoding="utf-8")
    audit_module("ExactExtendedArithmetic", [])
    logs = []
    for module, targets in TARGETS.items():
        source = (SOURCES / (module + ".lean")).read_text(encoding="utf-8")
        if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(targets):
            raise ValueError("unexpected sqrt/FMA theorem inventory")
        (build / (module + ".lean")).write_text(source, encoding="utf-8")
        logs.append(audit_module(module, ["AxiomADResearch." + module + "." + n for n in targets]))
    check_complete_premises("\n".join(logs))
    observed = extended_contracts(report["modules"])
    if bootstrap:
        if LOCK.exists():
            raise ValueError("refusing to overwrite an existing extension lock")
        write(LOCK, observed)
    elif not LOCK.is_file() or read(LOCK) != observed:
        raise ValueError("sqrt/FMA extension contract or dependency lock mismatch")
    report["extended"] = {"status": "passed", "old_blocks_unchanged": old_count, "new_blocks": new_count,
                          "new_declarations": sum(report["modules"][n]["declarations"] for n in ("ExactExtendedArithmetic", *TARGETS)),
                          "target_theorems": sum(map(len, TARGETS.values())), "contract_fingerprints": observed,
                          "complete_bounded_exact_policy_paths": ["sqrt", "fma"],
                          "whole_group_l4_promotions": 0}
    print("PASS: sqrt and FMA local exact-policy refinement; no whole-group L4 promotion.", flush=True)
