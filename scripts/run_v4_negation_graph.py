#!/usr/bin/env python3
"""Raw-word negation/literal SSA graph refinement; not whole V4 L4.

Use run_rounded_arithmetic.py --wide --v4 --negation-graph.
"""
import json
import re
import shutil

from native_integrity import ROOT, fingerprints, read, write
from run_wire_refinement import check_proof_closure, digest

VERIFY = ROOT / "research/verification"
SOURCES = VERIFY / "v4-negation-graph"
RUST = ROOT / "research/runtime/rust/src"
LOCK = SOURCES / "contracts.lock.json"
TARGETS = {
    "NativeV4NegationGraphPlan": (
        "resolves_input",
        "resolves_missing",
        "resolves_literal",
        "resolves_neg",
        "resolve_loop_spec",
        "resolve_path_spec",
        "valid_loop_spec",
        "valid_graph_spec",
        "valid_has_path",
        "resolves_leaf_valid",
    ),
    "NativeV4NegationProjection": (
        "countPrefix_le",
        "countPrefix_succ",
        "coordinatePrefix_succ",
        "active_projection_spec",
        "countPrefix_mono",
        "selected_coordinate_bound",
        "prepare_spec",
    ),
    "NativeV4NegationGraphEval": (
        "finite_words_spec",
        "read_value_spec",
        "read_tangent_spec",
        "finish_spec",
        "evaluate_spec",
        "gradient_word_spec",
        "hvp_word_spec",
    ),
    "NativeV4NegationGraphReal": (
        "factor_cast",
        "resolves_graph_value",
        "graph_value_unique",
        "plan_leaf_perturbed",
        "plan_graph_model",
        "graph_partial",
        "graph_jvp",
        "graph_hvp",
    ),
    "NativeV4NegationGraphComplete": (
        "request_plan_valid",
        "expected_value_real",
        "expected_tangent_real",
        "result_real_value",
        "getter_gradient_real",
        "getter_hvp_real",
        "complete_result_of_post",
        "evaluate_graph_refinement",
    ),
}


def split_graph_extension(original, expanded):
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
                 VERIFY / "wide-rounded-arithmetic/WideRoundedArithmetic.lean",
                 VERIFY / "v4-arithmetic/V4Arithmetic.lean"):
        _, earlier = split(path.read_text(encoding="utf-8"))
        if old.keys() & earlier.keys():
            raise ValueError("overlapping extraction declarations")
        old.update(earlier)
    new_header, new = split(expanded)
    if new_header != header or any(new.get(k) != v for k, v in old.items()):
        raise ValueError("earlier extracted declarations changed")
    extra = new.keys() - old.keys()
    if not extra or not all("v4_negation_graph::" in k for k in extra):
        raise ValueError("unexpected graph extraction extension")
    head = new_header.replace("public import Aeneas", "public import V4Arithmetic")
    return (head + "\n" + "\n\n".join(v for k, v in new.items() if k in extra)
            + "\n\nend native_guards\n", len(old), len(extra))


def graph_contracts(modules):
    check_proof_closure(modules)
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + module,
                         "theorems": list(targets)} for module, targets in TARGETS.items()], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    # Caller hashes record the reviewed adapter, not its formal refinement.
    sources = [RUST / name for name in ("native_guards.rs", "v4_negation_graph.rs",
               "v4_bulk.rs", "v4_bulk/checked.rs", "lib.rs")]
    sources += [VERIFY / folder / "contracts.lock.json" for folder in
                ("rounded-arithmetic", "wide-rounded-arithmetic", "v4-arithmetic")]
    sources += sorted(SOURCES.glob("*.lean"))
    return {"schema_version": 1,
            "source_sha256": {str(x.relative_to(ROOT)): digest(x.read_bytes()) for x in sources},
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def check_total_premises(module, text):
    premises = {row["theorem"]: row["premises"] for row in
                (json.loads(line.split("PREMISES: ", 1)[1]) for line in text.splitlines() if "PREMISES: " in line)}
    total = {
        "NativeV4NegationGraphPlan": ("resolve_path_spec", "valid_graph_spec"),
        "NativeV4NegationProjection": ("active_projection_spec", "prepare_spec"),
        "NativeV4NegationGraphEval": ("evaluate_spec", "gradient_word_spec", "hvp_word_spec"),
        "NativeV4NegationGraphComplete": ("evaluate_graph_refinement",),
    }
    for name in total.get(module, ()):
        if premises.get("AxiomADResearch." + module + "." + name) != []:
            raise ValueError(f"public graph theorem has an extra premise: {name}")


def verify_graph_lock(modules, bootstrap=False):
    observed = graph_contracts(modules)
    if bootstrap:
        if LOCK.exists():
            raise ValueError("refusing to overwrite an existing graph lock")
        write(LOCK, observed)
    elif not LOCK.is_file() or read(LOCK) != observed:
        raise ValueError("V4 negation graph contract or dependency lock mismatch")
    return observed


def audit_graph(out, build, extract, audit_module, report, original, bootstrap=False):
    if (RUST / "lib.rs").read_text().count("pub mod v4_negation_graph;") != 1:
        raise ValueError("missing public raw-word graph module binding")
    extension = out / "negation-graph-extension"
    extension.mkdir()
    names = ("rounded_arithmetic", "wide_rounded_arithmetic", "v4_arithmetic", "v4_negation_graph")
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\n" + "".join(f"pub mod {name};\n" for name in names),
        encoding="utf-8")
    for name in names:
        shutil.copyfile(RUST / (name + ".rs"), extension / (name + ".rs"))
    expanded = extract("native_guards", "NativeGuards", extension, "negation-graph-extended")
    source, old_count, new_count = split_graph_extension(original, expanded.read_text(encoding="utf-8"))
    if source != (SOURCES / "V4NegationGraph.lean").read_text(encoding="utf-8"):
        raise ValueError("fresh negation graph extraction differs from the reviewed snapshot")
    (build / "V4NegationGraph.lean").write_text(source, encoding="utf-8")
    audit_module("V4NegationGraph", [])
    for module, targets in TARGETS.items():
        source = (SOURCES / (module + ".lean")).read_text(encoding="utf-8")
        if set(re.findall(r"(?m)^theorem (\w+)", source)) != set(targets):
            raise ValueError("unexpected negation graph proof inventory")
        (build / (module + ".lean")).write_text(source, encoding="utf-8")
        text = audit_module(module, ["AxiomADResearch." + module + "." + n for n in targets])
        check_total_premises(module, text)
    observed = verify_graph_lock(report["modules"], bootstrap)
    report["negation_graph"] = {"status": "passed", "target_theorems": sum(map(len, TARGETS.values())),
                    "old_blocks_unchanged": old_count, "new_blocks": new_count,
                    "new_declarations": sum(report["modules"][name]["declarations"] for name in ("V4NegationGraph", *TARGETS)),
                    "contract_fingerprints": observed, "snapshot_matches": True,
                    "scoped_graph_l4_paths": 1, "whole_group_l4_promotions": 0}
    print("PASS: exact raw-word scalar negation/literal SSA graph; typed adapter and mixed V4 remain open.", flush=True)
