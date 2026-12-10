#!/usr/bin/env python3
"""Re-extract the nine-operator SSA extension without changing prior blocks.

The extended public AD graph is experimental. This check is deliberately
separate from the completed classical three-operator SSA refinement.
"""
import shutil

from native_integrity import read
from run_wire_refinement import ROOT, digest
from run_exact_matvec_composition import RUST, VERIFY, STAGES as COMPOSITION, split_blocks, stage_contracts
from run_exact_matvec_pullback import BASE, NATIVE, audit_targets, check_lock
from run_exact_ssa import STAGES as SSA

SOURCES = VERIFY / "exact-ssa-extended"
MODULES = (*NATIVE, *(s[3] for s in (*COMPOSITION, *SSA)), "exact_matvec_ssa",
           "exact_negation", "rounded_arithmetic", "exact_extended_arithmetic", "exact_ssa_extended")
SNAPSHOTS = (*BASE, ("exact-matvec-pullback", "ExactMatvecPullback"),
             *((s[1], s[2]) for s in (*COMPOSITION, *SSA)),
             ("exact-matvec-ssa", "ExactMatvecSsa"),
             ("rounded-arithmetic", "RoundedArithmetic"),
             ("exact-extended-arithmetic", "ExactExtendedArithmetic"))


def extended_snapshot(original, combined):
    header, earlier = split_blocks(original)
    for directory, module in SNAPSHOTS:
        _, blocks = split_blocks((VERIFY / directory / (module + ".lean")).read_text(encoding="utf-8"))
        if earlier.keys() & blocks.keys():
            raise ValueError("overlapping reviewed declaration: " + module)
        earlier.update(blocks)
    new_header, new = split_blocks(combined)
    if header != new_header or any(new.get(key) != value for key, value in earlier.items()):
        raise ValueError("extended SSA extraction changed an earlier declaration")
    extra = {key: value for key, value in new.items() if key not in earlier}
    if not extra or not all("::exact_negation::" in k or "::exact_ssa_extended::" in k for k in extra):
        raise ValueError("unexpected extended SSA declarations")
    if not any("::exact_negation::" in k for k in extra) or not any("::exact_ssa_extended::" in k for k in extra):
        raise ValueError("missing extended SSA declarations")
    header = header.replace("public import Aeneas", "public import ExactMatvecSsa\npublic import ExactExtendedArithmetic")
    return header + "\n" + "\n\n".join(extra.values()) + "\n\nend native_guards\n", len(earlier), len(extra)


def check_extraction(out, extract, original):
    if (RUST / "lib.rs").read_text(encoding="utf-8").count("pub mod exact_ssa_extended;") != 1:
        raise ValueError("missing public extended SSA module")
    extension = out / "exact-ssa-extended-extraction"
    extension.mkdir()
    (extension / "native_guards.rs").write_text(
        (RUST / "native_guards.rs").read_text(encoding="utf-8") +
        "\nextern crate self as native_guards;\n" + "".join(f"pub mod {n};\n" for n in MODULES), encoding="utf-8")
    for name in MODULES:
        shutil.copyfile(RUST / (name + ".rs"), extension / (name + ".rs"))
    expanded = extract("native_guards", "NativeGuards", extension, "exact-ssa-extended")
    source, old_count, new_count = extended_snapshot(original, expanded.read_text(encoding="utf-8"))
    if source != (SOURCES / "ExactSsaExtended.lean").read_text(encoding="utf-8"):
        raise ValueError("fresh extended SSA extraction differs from reviewed snapshot")
    return source, old_count, new_count


STAGE = ("ssa_extended_edges", "exact-ssa-extended", "ExactSsaExtended", "exact_ssa_extended", {
    "NativeExactSsaExtendedEdges": (
        "product_spec", "sum_spec", "accumulation_functional", "accumulation_length",
        "accumulate_spec", "optional_functional", "node_functional", "reverse_node_spec",
    ),
}, ("NativeExactSsaExtendedEdges.reverse_node_spec",))


def contracts(modules):
    reverse = VERIFY / "exact-ssa-reverse/contracts.lock.json"
    observed = stage_contracts(modules, STAGE, reverse)
    sources = observed["source_sha256"]
    # The compiled generated module also imports the local sqrt/FMA and
    # nested negation implementations. Bind those reviewed source closures.
    for directory in ("exact-extended-arithmetic", "exact-negation"):
        lock = VERIFY / directory / "contracts.lock.json"
        for name, expected in read(lock)["source_sha256"].items():
            if digest((ROOT / name).read_bytes()) != expected:
                raise ValueError("extended SSA dependency source changed: " + name)
            if name in sources and sources[name] != expected:
                raise ValueError("conflicting extended SSA dependency: " + name)
            sources[name] = expected
        sources[str(lock.relative_to(ROOT))] = digest(lock.read_bytes())
    return observed


def audit_edges(build, audit_module, report, bootstrap=False):
    if report.get("ssa_extended_extraction", {}).get("status") != "extraction_only":
        raise ValueError("extended edge audit requires fresh extraction")
    if report.get("ssa_reverse", {}).get("status") != "passed":
        raise ValueError("extended edge audit requires locked reverse SSA dependency")
    from run_exact_ssa_post import STAGES as POST
    dep = VERIFY / "exact-ssa/contracts.lock.json"
    lock = VERIFY / "exact-ssa-reverse/contracts.lock.json"
    if stage_contracts(report["modules"], POST[0], dep) != read(lock):
        raise ValueError("extended edge reverse dependency lock mismatch")
    name, directory, _, _, targets, public = STAGE
    audit_targets(build, audit_module, VERIFY / directory, targets, ["AxiomADResearch." + n for n in public])
    observed = contracts(report["modules"])
    check_lock(SOURCES / "contracts.lock.json", observed, bootstrap)
    report[name] = {"status": "passed", "target_theorems": sum(map(len, targets.values())),
                    "contract_fingerprints": observed, "whole_group_l4_promotions": 0}
    print("PASS: extended SSA ordered edge policy (not extended graph AD)", flush=True)
