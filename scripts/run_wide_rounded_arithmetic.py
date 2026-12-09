#!/usr/bin/env python3
"""Wide finite arithmetic proof extension for run_rounded_arithmetic.py.

This shares the freshly audited round-96 dependency closure. It never modifies
an existing proof lock, and verifies the actual extracted wide Rust module.
"""
from pathlib import Path
import json
import re
import shutil

from native_integrity import ROOT, fingerprints, read, write
from run_wire_refinement import check_proof_closure, digest

SOURCES = ROOT / "research/verification/wide-rounded-arithmetic"
RUST = ROOT / "research/runtime/rust/src"
LOCK = SOURCES / "contracts.lock.json"
PROOF = "NativeWideRoundedProof"
TARGETS = (
    'close_difference_spec',
    'compare_ordered_sum_spec',
    'compare_sum_spec',
    'compareCode_bound',
    'compareCode_difference',
    'reverse_compare_spec',
    'compare_twice_abs_spec',
    'sum_sign_spec',
    'round_sum_loop_spec',
    'signed_sum_identity',
    'sumMag_signed',
    'sumMag_abs',
    'sumNegative_zero',
    'round_sum_spec',
    'wide_add_words_spec',
    'wide_sub_words_spec',
    'wide_fma_words_spec',
    'parts_admission',
    'nearestPost_admits',
    'wide_add_admission',
    'finiteInput_flip',
    'wide_fma_admission',
    'wide_add_total',
    'wide_sub_total',
    'wide_fma_total',
)


def split_wide_extension(original, extended):
    """Verify exact preservation of base extraction; retain only new blocks."""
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
        raise ValueError("wide extension modified previously extracted declarations")
    if not nm.keys()-om.keys() or not all("wide_rounded_arithmetic" in k for k in nm.keys()-om.keys()):
        raise ValueError("unexpected wide extension declarations")
    head = nb[0].replace("public import Aeneas", "public import NativeGuards")
    return (head + "\n" + "\n".join(x for x in nb[1:] if x.splitlines()[0] not in om)
            + "\nend native_guards\n"), len(om), len(nm)-len(om)


def wide_contracts(modules):
    check_proof_closure(modules)
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + PROOF,
                        "theorems": list(TARGETS)}], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    sources = [RUST / "wide_rounded_arithmetic.rs", SOURCES / "WideRoundedArithmetic.lean",
               ROOT / "research/verification/rounded-arithmetic/contracts.lock.json",
               ROOT / "research/verification/rounded-arithmetic/NativeRoundedArithmeticProof.lean"]
    return {"schema_version": 1,
            "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def verify_wide_lock(modules, bootstrap=False):
    observed = wide_contracts(modules)
    if bootstrap:
        if LOCK.exists():
            raise ValueError("refusing to overwrite an existing wide lock")
        write(LOCK, observed)
    elif not LOCK.is_file() or read(LOCK) != observed:
        raise ValueError("wide arithmetic contract or dependency lock mismatch")
    return observed


def check_total_premises(text):
    premises = {row["theorem"]: row["premises"] for row in
                (json.loads(line.split("PREMISES: ", 1)[1]) for line in text.splitlines() if "PREMISES: " in line)}
    for name in ("wide_add_total", "wide_sub_total", "wide_fma_total"):
        if premises.get("AxiomADResearch." + PROOF + "." + name) != []:
            raise ValueError(f"public total theorem has an extra premise: {name}")


def audit_wide(out, build, extract, audit_module, report, original, bootstrap=False):
    if (RUST / "lib.rs").read_text().count("pub mod wide_rounded_arithmetic;") != 1:
        raise ValueError("wide public module binding missing")
    extension = out / "wide-extension"
    extension.mkdir()
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\npub mod wide_rounded_arithmetic;\n", encoding="utf-8")
    shutil.copyfile(RUST / "wide_rounded_arithmetic.rs", extension / "wide_rounded_arithmetic.rs")
    expanded = extract("native_guards", "NativeGuards", extension, "wide-extended")
    source, old_count, new_count = split_wide_extension(original, expanded.read_text(encoding="utf-8"))
    if source != (SOURCES / "WideRoundedArithmetic.lean").read_text(encoding="utf-8"):
        raise ValueError("fresh wide extraction differs from the reviewed snapshot")
    (build / "WideRoundedArithmetic.lean").write_text(source, encoding="utf-8")
    audit_module("WideRoundedArithmetic", [])
    source = (SOURCES / (PROOF + ".lean")).read_text(encoding="utf-8")
    if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(TARGETS):
        raise ValueError("unexpected wide proof inventory")
    (build / (PROOF + ".lean")).write_text(source, encoding="utf-8")
    names = ["AxiomADResearch." + PROOF + "." + n for n in TARGETS]
    text = audit_module(PROOF, names)
    check_total_premises(text)
    observed = verify_wide_lock(report["modules"], bootstrap)
    report["wide"] = {"status": "passed", "target_theorems": len(TARGETS),
                      "old_blocks_unchanged": old_count, "new_blocks": new_count,
                      "new_declarations": sum(report["modules"][name]["declarations"] for name in ("WideRoundedArithmetic", PROOF)),
                      "contract_fingerprints": observed, "snapshot_matches": True,
                      "complete_finite_primitive_paths": ["add", "sub", "fma"],
                      "whole_group_l4_promotions": 0}
    print("PASS: full finite-domain integer nearest-even add/sub/FMA; no whole-group L4 promotion.", flush=True)
