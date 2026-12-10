#!/usr/bin/env python3
"""Fresh native extraction and strict contract audits for rounds 113–115."""
import re
import shutil

from native_integrity import ROOT, fingerprints, read
from run_exact_matvec_pullback import (
    BASE, HVP_LOCK, HVP_TARGETS, NATIVE, PULLBACK, PULLBACK_LOCK,
    PULLBACK_TARGETS, audit_targets, check_lock, contracts as pullback_contracts,
)
from run_wire_refinement import check_proof_closure, digest

VERIFY = ROOT / "research/verification"
RUST = ROOT / "research/runtime/rust/src"
STAGES = (
    ("matvec_all", "exact-matvec-all", "ExactMatvecAll", "exact_matvec_all", {
        "NativeExactMatvecAllProof": (
            "output_count_spec", "coord_functional", "coord_spec", "array_functional",
            "array_loop_spec", "array_policy", "coord_value", "array_coordinate_post",
            "array_policy_value", "array_complete",
        ),
    }, ("NativeExactMatvecAllProof.array_complete",)),
    ("matvec_graph", "exact-matvec-graph", "ExactMatvecGraph", "exact_matvec_graph", {
        "NativeExactMatvecGraphProof": (
            "node_functional", "graph_functional", "graph_policy", "node_value",
            "graph_calculus", "graph_policy_value", "graph_complete",
        ),
    }, ("NativeExactMatvecGraphProof.graph_complete",)),
    ("matvec_dynamic", "exact-matvec-dynamic", "ExactMatvecDynamic", "exact_matvec_dynamic", {
        "NativeExactMatvecDynamicCalculus": (
            "line_derivative", "column_curve", "matrix_curve", "column_line", "matrix_line",
            "tangent_x_split", "tangent_a_split",
        ),
        "NativeExactMatvecDynamicProof": (
            "extent_spec", "column_prefix_unique", "column_prefix_failure", "dynamic_step_spec",
            "column_loop_spec", "column_functional", "column_policy", "matrix_functional",
            "matrix_policy", "column_prefix_value", "column_value_real", "column_tangent_real",
            "matrix_value_real", "matrix_tangent_real", "column_policy_value", "matrix_policy_value",
            "column_complete", "matrix_complete",
        ),
    }, ("NativeExactMatvecDynamicProof.column_complete", "NativeExactMatvecDynamicProof.matrix_complete")),
)


def split_blocks(text):
    if text.count("\nend native_guards") != 1:
        raise ValueError("unexpected extraction namespace layout")
    parts = re.split(r"\n(?=/-- \[native_guards::)", text.split("\nend native_guards")[0])
    mapping = {b.splitlines()[0]: b.strip() for b in parts[1:]}
    if len(mapping) != len(parts) - 1:
        raise ValueError("duplicate extraction declaration")
    return parts[0], mapping


def split_combined(original, combined, through=3, stages=STAGES):
    """Preserve every old declaration and partition only the new extension."""
    header, old = split_blocks(original)
    for directory, module in (*BASE, (PULLBACK.name, "ExactMatvecPullback")):
        _, earlier = split_blocks((VERIFY / directory / (module + ".lean")).read_text(encoding="utf-8"))
        if old.keys() & earlier.keys():
            raise ValueError("overlapping earlier extraction declarations")
        old.update(earlier)
    new_header, new = split_blocks(combined)
    if header != new_header or any(new.get(k) != v for k, v in old.items()):
        raise ValueError("composition extraction modified an earlier declaration")
    extra = new.keys() - old.keys()
    result = []
    prev = "ExactMatvecPullback"
    old_count = len(old)
    for _, _, module, rust, _, _ in stages[:through]:
        selected = [k for k in new if k in extra and f"::{rust}::" in k]
        if not selected:
            raise ValueError(f"missing generated module: {module}")
        head = header.replace("public import Aeneas", "public import " + prev)
        source = head + "\n" + "\n\n".join(new[k] for k in selected) + "\n\nend native_guards\n"
        result.append((source, old_count, len(selected)))
        extra.difference_update(selected)
        old_count += len(selected)
        prev = module
    if extra:
        raise ValueError("unexpected composition extraction declarations")
    return result


def stage_contracts(modules, stage, dependency):
    check_proof_closure(modules)
    _, directory, _, rust, targets, _ = stage
    rows = {r["name"]: dict(r, module=name + ".lean") for name, m in modules.items()
            for r in m["kernel_declarations"]}
    reg = {"modules": [{"kind": "native", "namespace": "AxiomADResearch." + module,
                        "theorems": list(names)} for module, names in targets.items()], "algorithms": []}
    fps = fingerprints(rows, reg, full=True)
    previous = read(dependency)
    sources = dict(previous["source_sha256"])
    for name, expected in sources.items():
        if digest((ROOT / name).read_bytes()) != expected:
            raise ValueError("composition dependency source changed: " + name)
    for path in (dependency, RUST / (rust + ".rs"), *sorted((VERIFY / directory).glob("*.lean"))):
        sources[str(path.relative_to(ROOT))] = digest(path.read_bytes())
    return {"schema_version": 1, "source_sha256": sources,
            "contracts": {n: v["sha256"] for n, v in fps.items()}}


def audit_composition(out, build, extract, audit_module, report, original, through=3, bootstrap=()):
    if not 1 <= through <= len(STAGES):
        raise ValueError("invalid composition audit stage")
    if report.get("matvec_hvp", {}).get("status") != "passed":
        raise ValueError("composition audit requires successful fixed-seed HVP audit")
    if pullback_contracts(report["modules"], PULLBACK_TARGETS) != read(PULLBACK_LOCK):
        raise ValueError("composition dependency pullback lock mismatch")
    if pullback_contracts(report["modules"], HVP_TARGETS, hvp=True) != read(HVP_LOCK):
        raise ValueError("composition dependency HVP lock mismatch")
    native = (*NATIVE, *(stage[3] for stage in STAGES[:through]))
    lib = (RUST / "lib.rs").read_text(encoding="utf-8")
    for module in native:
        if lib.count(f"pub mod {module};") != 1:
            raise ValueError("public exact module binding missing: " + module)
    extension = out / "matvec-composition-extension"
    extension.mkdir()
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\n" + "".join(f"pub mod {n};\n" for n in native), encoding="utf-8")
    for name in native:
        shutil.copyfile(RUST / (name + ".rs"), extension / (name + ".rs"))
    expanded = extract("native_guards", "NativeGuards", extension, "exact-matvec-composition")
    parts = split_combined(original, expanded.read_text(encoding="utf-8"), through)
    dependency = HVP_LOCK
    for stage, (source, old_count, new_count) in zip(STAGES[:through], parts):
        name, directory, module, _, targets, public = stage
        path = VERIFY / directory
        if source != (path / (module + ".lean")).read_text(encoding="utf-8"):
            raise ValueError("fresh composition extraction differs from reviewed snapshot: " + module)
        (build / (module + ".lean")).write_text(source, encoding="utf-8")
        audit_module(module, [])
        audit_targets(build, audit_module, path, targets, ["AxiomADResearch." + n for n in public])
        observed = stage_contracts(report["modules"], stage, dependency)
        lock = path / "contracts.lock.json"
        check_lock(lock, observed, name in bootstrap)
        report[name] = {"status": "passed", "old_blocks_unchanged": old_count, "new_blocks": new_count,
                        "target_theorems": sum(map(len, targets.values())),
                        "contract_fingerprints": observed, "whole_group_l4_promotions": 0}
        dependency = lock
        print("PASS: exact composition stage " + name, flush=True)
