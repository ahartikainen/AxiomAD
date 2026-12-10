#!/usr/bin/env python3
"""Classical composed matrix-objective refinement on both locked SSA branches."""
from native_integrity import read
from run_exact_matvec_composition import VERIFY, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_exact_ssa_post import MATRIX_STAGE, STAGES
from run_wire_refinement import ROOT, digest

STAGE = ("matvec_ssa_classical", "exact-matvec-ssa-classical", None, "exact_matvec_ssa", {
    "NativeExactMatvecSsaCalculus": (
        "downstream_chain", "row_perturb_x", "row_perturb_a", "partial_x_eq", "partial_a_eq",
    ),
    "NativeExactMatvecSsaClassicalProof": (
        "input_curve_deriv", "row_matches", "prefix_along_matches", "ad_along_matches",
        "word_matches_value", "seed_get", "column_matches", "matrix_matches", "exported_get",
        "wrapper_classical_value", "classical_complete",
    ),
}, ("NativeExactMatvecSsaClassicalProof.classical_complete",))


def contracts(modules):
    """Lock both dependency branches, not just the native wrapper policy."""
    wrapper = VERIFY / "exact-matvec-ssa" / "contracts.lock.json"
    classical = VERIFY / "exact-ssa-classical" / "contracts.lock.json"
    observed = stage_contracts(modules, STAGE, wrapper)
    sources = observed["source_sha256"]
    for name, expected in read(classical)["source_sha256"].items():
        if digest((ROOT / name).read_bytes()) != expected:
            raise ValueError("classical SSA dependency source changed: " + name)
        if name in sources and sources[name] != expected:
            raise ValueError("conflicting matrix classical dependency: " + name)
        sources[name] = expected
    sources[str(classical.relative_to(ROOT))] = digest(classical.read_bytes())
    return observed


def audit_matvec_ssa_classical(build, audit_module, report, bootstrap=False):
    wrapper = VERIFY / "exact-matvec-ssa" / "contracts.lock.json"
    classical = VERIFY / "exact-ssa-classical" / "contracts.lock.json"
    seeds = VERIFY / "exact-ssa-seeds" / "contracts.lock.json"
    transpose = VERIFY / "exact-ssa-transpose" / "contracts.lock.json"
    for key, stage, lock, dep in (
        ("matvec_ssa_wrapper", MATRIX_STAGE, wrapper, seeds),
        ("ssa_classical", STAGES[-1], classical, transpose),
    ):
        if report.get(key, {}).get("status") != "passed":
            raise ValueError("matrix classical audit requires " + key)
        if stage_contracts(report["modules"], stage, dep) != read(lock):
            raise ValueError("matrix classical dependency lock mismatch: " + key)
    name, directory, _, _, targets, public = STAGE
    path = VERIFY / directory
    audit_targets(build, audit_module, path, targets, ["AxiomADResearch." + n for n in public])
    observed = contracts(report["modules"])
    check_lock(path / "contracts.lock.json", observed, bootstrap)
    report[name] = {"status": "passed", "target_theorems": sum(map(len, targets.values())),
                    "contract_fingerprints": observed, "whole_group_l4_promotions": 0}
    print("PASS: exact integrated matrix SSA classical value/JVP/gradient/HVP", flush=True)
