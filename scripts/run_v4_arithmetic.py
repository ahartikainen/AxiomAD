#!/usr/bin/env python3
"""Production V4 integer dispatcher and local negation refinement extension.

Run through run_rounded_arithmetic.py --wide --v4. Earlier locked dependency
proofs are checked first. This is not a whole prepared-plan refinement audit.
"""
from pathlib import Path
import json
import re
import shutil

from native_integrity import ROOT, fingerprints, read, write
from run_wire_refinement import check_proof_closure, digest

VERIFY = ROOT / "research/verification"
SOURCES = VERIFY / "v4-arithmetic"
RUST = ROOT / "research/runtime/rust/src"
LOCK = SOURCES / "contracts.lock.json"
TARGETS = {
    "NativeV4ArithmeticProof": ("negate_word_both", "integer_candidate_spec"),
    "NativeV4NegationNode": (
        "negate_word_both", "decode_one", "decode_minus_one", "decode_pos_zero",
        "decode_neg_zero", "negation_node_spec", "negReal_hasDerivAt",
        "negReal_deriv", "negReal_second", "node_rat_to_real", "negation_node_refinement",
    ),
    "NativeV4NegationPull": (
        "finite_sub_word_spec", "finite_sub_accept_finite", "negation_pull_spec",
        "pull_accepted_finite", "pull_error_bound",
    ),
}


def split_v4_extension(original, expanded):
    """Check every earlier block exactly; retain only the new extracted module."""
    def split(text):
        if text.count("\nend native_guards") != 1:
            raise ValueError("unexpected extraction namespace layout")
        blocks = re.split(r"\n(?=/-- \[native_guards::)", text.split("\nend native_guards")[0])
        mapping = {b.splitlines()[0]: b.strip() for b in blocks[1:]}
        if len(mapping) != len(blocks) - 1:
            raise ValueError("duplicate extraction declaration")
        return blocks[0], mapping

    header, old = split(original)
    for path in (VERIFY / "rounded-arithmetic/RoundedArithmetic.lean",
                 VERIFY / "wide-rounded-arithmetic/WideRoundedArithmetic.lean"):
        _, earlier = split(path.read_text(encoding="utf-8"))
        if old.keys() & earlier.keys():
            raise ValueError("overlapping extraction declarations")
        old.update(earlier)
    new_header, new = split(expanded)
    if new_header != header or any(new.get(k) != v for k, v in old.items()):
        raise ValueError("earlier extracted declarations changed")
    extra = new.keys() - old.keys()
    if not extra or not all("v4_arithmetic" in k for k in extra):
        raise ValueError("unexpected V4 extraction extension")
    head = new_header.replace("public import Aeneas", "public import RoundedArithmetic\npublic import WideRoundedArithmetic")
    return (head + "\n" + "\n\n".join(v for k, v in new.items() if k in extra)
            + "\n\nend native_guards\n", len(old), len(extra))


def v4_contracts(modules):
    check_proof_closure(modules)
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + module,
                         "theorems": list(targets)} for module, targets in TARGETS.items()], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    # These hashes bind the reviewed caller versions, not a proof of their
    # complete control flow or typed graph/arena correspondence.
    sources = [RUST / name for name in ("native_guards.rs", "rounded_arithmetic.rs",
               "wide_rounded_arithmetic.rs", "v4_arithmetic.rs", "checked_scalar.rs",
               "v4_bulk.rs", "v4_bulk/checked.rs", "lib.rs")]
    for folder in ("rounded-arithmetic", "wide-rounded-arithmetic"):
        sources += [VERIFY / folder / "contracts.lock.json"]
    sources += sorted(SOURCES.glob("*.lean"))
    return {"schema_version": 1,
            "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def check_total_premises(module, text):
    premises = {row["theorem"]: row["premises"] for row in
                (json.loads(line.split("PREMISES: ", 1)[1]) for line in text.splitlines() if "PREMISES: " in line)}
    total = {
        "NativeV4ArithmeticProof": ("integer_candidate_spec",),
        "NativeV4NegationNode": ("negation_node_spec", "negation_node_refinement"),
        "NativeV4NegationPull": ("finite_sub_word_spec", "negation_pull_spec"),
    }
    for name in total.get(module, ()):
        if premises.get("AxiomADResearch." + module + "." + name) != []:
            raise ValueError(f"public local kernel has an extra premise: {name}")


def verify_v4_lock(modules, bootstrap=False):
    observed = v4_contracts(modules)
    if bootstrap:
        if LOCK.exists():
            raise ValueError("refusing to overwrite an existing V4 lock")
        write(LOCK, observed)
    elif not LOCK.is_file() or read(LOCK) != observed:
        raise ValueError("V4 arithmetic contract or dependency lock mismatch")
    return observed


def audit_v4(out, build, extract, audit_module, report, original, bootstrap=False):
    if (RUST / "lib.rs").read_text().count("mod v4_arithmetic;") != 1:
        raise ValueError("missing production V4 module binding")
    extension = out / "v4-extension"
    extension.mkdir()
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\npub mod rounded_arithmetic;\npub mod wide_rounded_arithmetic;\npub mod v4_arithmetic;\n", encoding="utf-8")
    for name in ("rounded_arithmetic.rs", "wide_rounded_arithmetic.rs", "v4_arithmetic.rs"):
        shutil.copyfile(RUST / name, extension / name)
    expanded = extract("native_guards", "NativeGuards", extension, "v4-extended")
    source, old_count, new_count = split_v4_extension(original, expanded.read_text(encoding="utf-8"))
    if source != (SOURCES / "V4Arithmetic.lean").read_text(encoding="utf-8"):
        raise ValueError("fresh V4 extraction differs from the reviewed snapshot")
    (build / "V4Arithmetic.lean").write_text(source, encoding="utf-8")
    audit_module("V4Arithmetic", [])
    for module, targets in TARGETS.items():
        source = (SOURCES / (module + ".lean")).read_text(encoding="utf-8")
        if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(targets):
            raise ValueError("unexpected V4 proof inventory")
        (build / (module + ".lean")).write_text(source, encoding="utf-8")
        text = audit_module(module, ["AxiomADResearch." + module + "." + n for n in targets])
        check_total_premises(module, text)
    observed = verify_v4_lock(report["modules"], bootstrap)
    report["v4"] = {"status": "passed", "target_theorems": sum(map(len, TARGETS.values())),
                    "old_blocks_unchanged": old_count, "new_blocks": new_count,
                    "new_declarations": sum(report["modules"][name]["declarations"] for name in ("V4Arithmetic", *TARGETS)),
                    "contract_fingerprints": observed, "snapshot_matches": True,
                    "whole_group_l4_promotions": 0}
    print("PASS: V4 integer candidate and negation local refinement; graph-level L4 remains open.", flush=True)
