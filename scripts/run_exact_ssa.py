#!/usr/bin/env python3
"""Fresh extraction and strict audits of the exact active-seed/SSA paths."""
import shutil

from native_integrity import read
from run_exact_matvec_composition import (
    RUST, VERIFY, STAGES as COMPOSITION, split_blocks, split_combined, stage_contracts,
)
from run_exact_matvec_pullback import NATIVE, HVP_LOCK, audit_targets, check_lock

STAGES = (
    ("matvec_active_all", "exact-matvec-active-all", "ExactMatvecActiveAll", "exact_matvec_active_all", {
        "NativeExactMatvecActiveAllProof": (
            "output_count_spec", "coord_functional", "coord_spec", "array_functional",
            "array_loop_spec", "array_policy", "coord_value", "array_coordinate_post",
            "array_policy_value", "array_complete",
        ),
    }, ("NativeExactMatvecActiveAllProof.array_complete",)),
    ("ssa_forward", "exact-ssa", "ExactSsa", "exact_ssa", {
        "NativeExactSsaForwardProof": (
            "binary_functional", "binary_policy", "next_functional", "next_spec",
            "prefix_functional", "prefix_length", "prefix_failure", "forward_functional",
            "forward_loop_spec", "cap_value", "forward_policy", "binary_matches",
            "input_matches", "curve_length", "prefix_matches", "forward_policy_value",
            "forward_complete",
        ),
    }, ("NativeExactSsaForwardProof.forward_complete",)),
)


def audit_ssa(out, build, extract, audit_module, report, original, through=2, bootstrap=()):
    if not 1 <= through <= len(STAGES):
        raise ValueError("invalid exact SSA audit stage")
    dep = HVP_LOCK
    for stage in COMPOSITION:
        name, directory, *_ = stage
        if report.get(name, {}).get("status") != "passed":
            raise ValueError("missing successful dependency audit: " + name)
        lock = VERIFY / directory / "contracts.lock.json"
        if stage_contracts(report["modules"], stage, dep) != read(lock):
            raise ValueError("SSA dependency lock mismatch: " + name)
        dep = lock
    # For the full batch also replay the experimental wrapper extraction.
    # Its generated snapshot is evidence of extraction only, not a proof.
    experimental = ("matvec_ssa", "exact-matvec-ssa", "ExactMatvecSsa", "exact_matvec_ssa", {}, ())
    stages = (*COMPOSITION, *STAGES[:through], *((experimental,) if through == 2 else ()))
    native = (*NATIVE, *(stage[3] for stage in stages))
    lib = (RUST / "lib.rs").read_text(encoding="utf-8")
    for module in native:
        if lib.count(f"pub mod {module};") != 1:
            raise ValueError("missing public module: " + module)
    extension = out / "exact-ssa-extension"
    extension.mkdir()
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\n" + "".join(f"pub mod {n};\n" for n in native), encoding="utf-8")
    for name in native:
        shutil.copyfile(RUST / (name + ".rs"), extension / (name + ".rs"))
    expanded = extract("native_guards", "NativeGuards", extension, "exact-ssa")
    parts = split_combined(original, expanded.read_text(encoding="utf-8"), len(stages), stages)
    for stage, (source, old_count, new_count) in zip(stages, parts):
        name, directory, module, _, targets, public = stage
        path = VERIFY / directory
        reviewed = (path / (module + ".lean")).read_text(encoding="utf-8")
        if name in {s[0] for s in COMPOSITION}:
            # Adding callers may reorder independent old declarations. Every
            # old declaration and header must remain byte-identical.
            if split_blocks(source) != split_blocks(reviewed):
                raise ValueError("old SSA dependency declaration changed: " + module)
            continue
        if source != reviewed:
            raise ValueError("fresh SSA extraction differs from reviewed snapshot: " + module)
        if name == "matvec_ssa":
            report[name] = {"status": "extraction_only", "old_blocks_unchanged": old_count,
                            "new_blocks": new_count, "whole_group_l4_promotions": 0}
            continue
        (build / (module + ".lean")).write_text(source, encoding="utf-8")
        audit_module(module, [])
        audit_targets(build, audit_module, path, targets, ["AxiomADResearch." + n for n in public])
        observed = stage_contracts(report["modules"], stage, dep)
        lock = path / "contracts.lock.json"
        check_lock(lock, observed, name in bootstrap)
        report[name] = {"status": "passed", "old_blocks_unchanged": old_count, "new_blocks": new_count,
                        "target_theorems": sum(map(len, targets.values())),
                        "contract_fingerprints": observed, "whole_group_l4_promotions": 0}
        dep = lock
        print("PASS: exact SSA stage " + name, flush=True)
