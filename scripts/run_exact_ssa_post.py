#!/usr/bin/env python3
"""Audit the reverse SSA continuation against the already locked forward tape."""

from native_integrity import read
from run_exact_matvec_composition import VERIFY, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock

STAGES = (
    ("ssa_reverse", "exact-ssa-reverse", None, "exact_ssa", {
        "NativeExactSsaReverseProof": (
            "edge_functional", "edge_spec", "step_functional", "step_length", "vec_read",
            "vec_write", "step_spec", "initial_length", "init_loop_spec", "initial_spec",
            "reverse_prefix_functional", "reverse_prefix_length", "reverse_prefix_failure",
            "reverse_functional", "reverse_loop_spec", "reverse_policy", "reverse_policy_value",
            "reverse_complete",
        ),
    }, ("NativeExactSsaReverseProof.reverse_complete",)),
    ("ssa_seeds", "exact-ssa-seeds", None, "exact_ssa", {
        "NativeExactSsaSeedProof": (
            "zero_curve", "one_curve", "edge_matches", "list_matches_set", "initial_matches",
            "step_matches", "reverse_prefix_matches", "ad_functional", "ad_policy",
            "ad_policy_value", "ad_complete",
        ),
    }, ("NativeExactSsaSeedProof.ad_complete",)),
)


def audit_ssa_post(build, audit_module, report, through=1, bootstrap=()):
    if not 1 <= through <= len(STAGES):
        raise ValueError("invalid reverse SSA audit stage")
    from run_exact_ssa import STAGES as FORWARD
    dep = VERIFY / "exact-ssa" / "contracts.lock.json"
    previous = VERIFY / "exact-matvec-active-all" / "contracts.lock.json"
    if report.get("ssa_forward", {}).get("status") != "passed":
        raise ValueError("reverse SSA audit requires successful forward audit")
    if stage_contracts(report["modules"], FORWARD[-1], previous) != read(dep):
        raise ValueError("forward SSA dependency lock mismatch")
    for stage in STAGES[:through]:
        name, directory, _, _, targets, public = stage
        path = VERIFY / directory
        audit_targets(build, audit_module, path, targets, ["AxiomADResearch." + n for n in public])
        observed = stage_contracts(report["modules"], stage, dep)
        lock = path / "contracts.lock.json"
        check_lock(lock, observed, name in bootstrap)
        report[name] = {"status": "passed", "target_theorems": sum(map(len, targets.values())),
                        "contract_fingerprints": observed, "whole_group_l4_promotions": 0}
        dep = lock
        print("PASS: reverse SSA stage " + name, flush=True)
