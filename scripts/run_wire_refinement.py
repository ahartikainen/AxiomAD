#!/usr/bin/env python3
"""Independent wire proof audit (includes the production decoder source).

With --snapshot-only, kernel-check the retained generated source without
claiming fresh extraction. Otherwise require the pinned Charon/Aeneas/Rust
nightly and regenerate it byte-for-byte. LEAN_PATH must include the compiled
Aeneas and Mathlib dependency paths (or supply --mathlib and --aeneas).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "research/verification/wire-refinement"
WIRE_RUST = ROOT / "research/runtime/rust/src/v4_bulk/certified_wire"
DECIMAL_SOURCE = WIRE_RUST / "candidate_decimal_bytes.rs"
GROUP_SOURCE = WIRE_RUST / "group_words.rs"
FRAMING_SOURCE = WIRE_RUST / "framing.rs"
DESCRIPTOR_SOURCE = WIRE_RUST / "descriptor.rs"
LEAN_PIN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
CHARON_PIN = "e24d723784bbaf54f33165d3b50ef1fe056de168"
AENEAS_PIN = "nightly-2026.12.07-7d2dc39"
NIGHTLY_PIN = "rustc 1.102.0-nightly (739adecd4 2026-11-24)"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
MODULES = (
    ("NativeWireRefinement", "AxiomADResearch.NativeWireRefinement", 18),
    ("NativePacketCodecRefinement", "AxiomADResearch.NativePacketCodecRefinement", 24),
    ("CandidateDecimalBytes", "candidate_decimal_bytes", 0),
    ("NativeDecimalCandidateProof", "AxiomADResearch.NativeDecimalCandidateProof", 9),
    ("GroupWords", "group_words", 0),
    ("NativeGroupWordsProof", "AxiomADResearch.NativeGroupWordsProof", 8),
    ("NativeCertifiedText", "AxiomADResearch.NativeCertifiedText", 0),
    ("NativeTextCodecProof", "AxiomADResearch.NativeTextCodecProof", 14),
    ("Framing", "framing", 0),
    ("NativeFramingProof", "AxiomADResearch.NativeFramingProof", 4),
    ("NativeDecimalTextProof", "AxiomADResearch.NativeDecimalTextProof", 7),
)
PRODUCTION_MODULES = (
    ("NativeProductionPacketProof", "AxiomADResearch.NativeProductionPacketProof", 13),
    ("NativeProductionTextGateProof", "AxiomADResearch.NativeProductionTextGateProof", 2),
    ("Descriptor", "descriptor", 0),
    ("NativeDescriptorProof", "AxiomADResearch.NativeDescriptorProof", 4),
    ("NativePublicResultProof", "AxiomADResearch.NativePublicResultProof", 15),
)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_source_binding() -> dict:
    """Bind historical reference blocks and current production sources.

    Textual provenance supplements (does not replace) the direct kernel
    theorems in the production bridge and text codec proof modules.
    """
    adapter = ROOT / "scripts/NativeCertifiedWorkspace.lean"
    request = ROOT / "research/verification/NativeCertifiedRequest.lean"
    text_codec = SOURCES / "NativeCertifiedText.lean"
    at = text_codec.read_text(encoding="utf-8")
    rt = request.read_text(encoding="utf-8")
    wt = (SOURCES / "NativeWireRefinement.lean").read_text(encoding="utf-8")
    pt = (SOURCES / "NativePacketCodecRefinement.lean").read_text(encoding="utf-8")
    blocks = [
        ("adapter_encode", text_codec, at[at.index("def encodeLine "):at.index("def splitFields ")].strip(), wt),
        ("adapter_split", text_codec, at[at.index("def splitFields "):at.index("def parseLine ")].strip(), wt),
        ("adapter_parse", text_codec, at[at.index("def parseLine "):at.index("/-- The marker")].replace("def parseLine ", "def parseLineChars ").strip(), wt),
        ("packet_types", request, rt[rt.index("structure GroupSpec "):rt.index("-- All fields")], pt),
        ("packet_word", request, rt[rt.index("def asWord "):rt.index("def asIndex ")], pt),
        ("packet_core", request, rt[rt.index("def GroupSpec.valid "):rt.index("theorem decode_exact ")], pt),
        ("receipt_take", request, rt[rt.index("def takeExact "):rt.index("def readGroup ")], wt),
    ]
    records = {}
    for key, path, block, target in blocks:
        if target.count(block) != 1:
            raise ValueError(f"Copied source differs from {path}: {key}")
        records[key] = {"source": str(path.relative_to(ROOT)),
                        "source_sha256": digest(path.read_bytes()),
                        "copied_block_sha256": digest(block.encode())}
    for key, path in (("production_decimal", DECIMAL_SOURCE), ("production_group_words", GROUP_SOURCE),
                      ("production_framing", FRAMING_SOURCE), ("production_descriptor", DESCRIPTOR_SOURCE),
                      ("production_adapter", adapter)):
        records[key] = {"source": str(path.relative_to(ROOT)), "source_sha256": digest(path.read_bytes())}
    bulk = WIRE_RUST.parent.parent / "v4_bulk.rs"
    records["production_public_types"] = {"source": str(bulk.relative_to(ROOT)),
                                          "source_sha256": digest(bulk.read_bytes())}
    caller = WIRE_RUST.parent / "certified.rs"
    records["production_caller"] = {"source": str(caller.relative_to(ROOT)),
                                    "source_sha256": digest(caller.read_bytes())}
    return records


# Lean creates code-generation helpers for total well-founded definitions.
# Only these explicitly identified helpers are permitted, and never as a
# transitive dependency of a target theorem.
CODEGEN_PARTIAL_ALLOWED = {
    "NativeWireRefinement": {"AxiomADResearch.NativeWireRefinement.readRadiusPairs._unsafe_rec"},
    "NativePacketCodecRefinement": {
        "AxiomADResearch.NativePacketCodecRefinement." + name + "._unsafe_rec"
        for name in ("activeSlots", "readGroups", "readOps")
    },
}


# Lean generates these unsafe executable constructor-index implementations
# for inductives. They are not axioms, and none may occur in the transitive
# dependency graph of any registered proof target. Do not permit other unsafe
# declarations or extend the allowlist based on compiler output.
CODEGEN_UNSAFE_ALLOWED = {
    "Descriptor": {"descriptor.Shape.ctorIdx._impl", "descriptor.ArithmeticOp.ctorIdx._impl"},
    # The two enums in v4_negation_graph.rs generate these constructor-index
    # implementations. The proof closure must not reach either helper.
    "V4NegationGraph": {"native_guards.v4_negation_graph.NegationOp.ctorIdx._impl",
                        "native_guards.v4_negation_graph.Leaf.ctorIdx._impl"},
    # The reviewed nine-variant Instruction enum generates a constructor
    # index implementation. It must not be in any target proof closure.
    "ExactSsaExtended": {"native_guards.exact_ssa_extended.Instruction.ctorIdx._impl"},
}


def check_proof_closure(modules: dict) -> None:
    rows = {r["name"]: r for m in modules.values() for r in m["kernel_declarations"]}
    pending = [n for m in modules.values() for n in m["axioms"]]
    visited = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        row = rows.get(name)
        if row:
            if row["unsafe"] or row["partial"] or row["kind"] == "axiom":
                raise ValueError(f"Proof dependency reaches unsafe, partial or axiomatic declaration: {name}")
            pending.extend(row["references"] + row["proof_references"])


def audit_log(text: str, expected: list[str], module: str) -> dict:
    audit = re.findall(r"RESEARCH AUDIT: (\d+) declarations, (\d+) theorems, (\d+) unsafe declarations", text)
    if len(audit) != 1:
        raise ValueError("Missing or duplicate kernel audit")
    count, theorems, unsafe = map(int, audit[0])
    rows = [json.loads(line.split("NATIVE DECL: ", 1)[1])
            for line in text.splitlines() if "NATIVE DECL: " in line]
    if count != len(rows) or any(r["kind"] == "axiom" for r in rows):
        raise ValueError("Incomplete, unsafe or axiomatic local declarations")
    by_name = {r["name"]: r for r in rows}
    unsafe_names = {r["name"] for r in rows if r["unsafe"]}
    if len(unsafe_names) != unsafe or not unsafe_names <= CODEGEN_UNSAFE_ALLOWED.get(module, set()):
        raise ValueError(f"Unexpected unsafe declarations: {unsafe_names}")
    for name in unsafe_names:
        parent = by_name.get(name.removesuffix(".ctorIdx._impl"))
        if not parent or parent["kind"] != "inductive" or parent["unsafe"] or parent["partial"]:
            raise ValueError(f"Unsafe generated constructor index without safe inductive: {name}")
    partials = {r["name"] for r in rows if r["partial"]}
    if not partials <= CODEGEN_PARTIAL_ALLOWED.get(module, set()):
        raise ValueError(f"Unexpected partial declarations: {partials - CODEGEN_PARTIAL_ALLOWED.get(module, set())}")
    for name in partials:
        parent = by_name.get(name.removesuffix("._unsafe_rec"))
        if not parent or parent["partial"] or parent["unsafe"] or parent["kind"] != "definition":
            raise ValueError(f"No total parent for generated helper: {name}")
    visited = set()
    pending = list(expected)
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        if name in partials or name in unsafe_names:
            raise ValueError(f"Target theorem depends on unsafe or partial helper: {name}")
        row = by_name.get(name)
        if row:
            pending.extend(row["references"] + row["proof_references"])

    actual = {r["name"] for r in rows if r["kind"] == "theorem"}
    if not set(expected) <= actual or len(actual) != theorems:
        raise ValueError("Missing theorem or incomplete theorem inventory")
    axioms = {}
    for name in expected:
        m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", text)
        if m:
            ax = {a.strip() for a in m.group(1).split(",") if a.strip()}
        elif f"'{name}' does not depend on any axioms" in text:
            ax = set()
        else:
            raise ValueError(f"Missing axiom report for {name}")
        if not ax <= ALLOW:
            raise ValueError(f"Unexpected axioms for {name}: {ax - ALLOW}")
        axioms[name] = sorted(ax)
    if "depends on unexpected axioms" in text:
        raise ValueError("Unexpected local axiom")
    return {"declarations": count, "local_theorems": theorems,
            "target_theorems": len(expected), "unsafe": unsafe,
            "axioms": axioms, "compiler_generated_partial": sorted(partials),
            "compiler_generated_unsafe": sorted(unsafe_names),
            "kernel_declarations": rows}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--lean-path", default=os.environ.get("LEAN_PATH", ""))
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--nightly", type=Path)
    parser.add_argument("--snapshot-only", action="store_true")
    parser.add_argument("--native-build", type=Path,
                        help="Compiled full native proof directory; also check production packet/gate bridge")
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--memory-mib", type=int, default=8192)
    args = parser.parse_args()
    if args.timeout <= 0 or args.memory_mib <= 0:
        parser.error("timeout and memory must be positive")
    if not args.snapshot_only and not (args.aeneas and args.nightly):
        parser.error("fresh extraction requires --aeneas and --nightly; or use --snapshot-only")
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error("Lean executable not found")
    lean = str(Path(lean).resolve())
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    build = output / "build"
    build.mkdir()
    paths = [str(build)]
    if args.native_build:
        native_build = args.native_build.resolve()
        if not (native_build / "NativeOutputBudget.olean").is_file():
            parser.error("--native-build must contain the compiled NativeOutputBudget dependency")
        paths.append(str(native_build))
    paths.extend(str(Path(p).resolve()) for p in args.lean_path.split(os.pathsep) if p)
    if args.mathlib:
        mathlib = args.mathlib.resolve()
        paths.append(str(mathlib / ".lake/build/lib/lean"))
        paths.extend(str(p) for p in sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean")))
    if args.aeneas:
        lib = args.aeneas.resolve() / "backends/lean/.lake/build/lib/lean"
        if lib.is_dir():
            paths.append(str(lib))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(dict.fromkeys(paths)), CARGO_NET_OFFLINE="true")
    report = {"status": "incomplete", "source_binding": check_source_binding(),
              "fresh_extraction": False, "versions": {}, "modules": {},
              "production_wire_sources": True, "production_packet_bridge": False, "strict_l4_promotions": 0}
    (output / "source-binding.json").write_text(json.dumps(report["source_binding"], indent=2) + "\n")

    def run(cmd, label, run_env=env):
        print(label, flush=True)
        log = output / (label + ".log")
        with log.open("w", encoding="utf-8") as fp:
            subprocess.run([str(x) for x in cmd], cwd=build, env=run_env,
                           stdout=fp, stderr=subprocess.STDOUT, check=True, timeout=args.timeout)
        return log.read_text(encoding="utf-8", errors="replace")

    def compile_lean(name):
        return run([lean, "-j1", f"-M{args.memory_mib}", "-DwarningAsError=true",
                    f"--root={build}", "-o", name + ".olean", name + ".lean"], name)

    def version(cmd, label, pin, run_env=env):
        out = run(cmd, label, run_env).strip()
        if pin not in out:
            raise ValueError(f"Unexpected {label}: {out}")
        report["versions"][label] = out

    try:
        version([lean, "--version"], "lean-version", LEAN_PIN)
        for name in ("ResearchAudit", "NativeIntegrity"):
            shutil.copyfile(ROOT / "scripts" / (name + ".lean"), build / (name + ".lean"))
            compile_lean(name)
        for p in SOURCES.iterdir():
            if p.suffix in {".lean", ".rs"}:
                shutil.copyfile(p, build / p.name)
        shutil.copyfile(DECIMAL_SOURCE, build / "candidate_decimal_bytes.rs")
        shutil.copyfile(GROUP_SOURCE, build / "group_words.rs")
        shutil.copyfile(FRAMING_SOURCE, build / "framing.rs")
        shutil.copyfile(DESCRIPTOR_SOURCE, build / "descriptor.rs")
        if not args.snapshot_only:
            aeneas = args.aeneas.resolve()
            nightly = args.nightly.resolve()
            rust_env = dict(env, PATH=str(nightly / "bin") + os.pathsep + env["PATH"],
                            LD_LIBRARY_PATH=os.pathsep.join(filter(None, [str(nightly / "lib"), env.get("LD_LIBRARY_PATH")])),
                            CHARON_TOOLCHAIN_IS_IN_PATH="1")
            version([nightly / "bin/rustc", "--version"], "rustc-version", NIGHTLY_PIN, rust_env)
            version([aeneas / "charon", "version"], "charon-version", CHARON_PIN, rust_env)
            version([aeneas / "aeneas", "-version"], "aeneas-version", AENEAS_PIN)
            for stem, module in (("candidate_decimal_bytes", "CandidateDecimalBytes"),
                                 ("group_words", "GroupWords"), ("framing", "Framing"),
                                 ("descriptor", "Descriptor")):
                run([aeneas / "charon", "rustc", "--preset", "aeneas", "--dest", build,
                     "--error-on-warnings", "--", "--crate-type=lib", "--edition=2021", stem + ".rs"], stem + "-charon", rust_env)
                (build / (module + ".lean")).unlink()
                run([aeneas / "aeneas", "-backend", "lean", "-abort-on-error", "-warnings-as-errors",
                     "-dest", build, build / (stem + ".llbc")], stem + "-aeneas")
                if (build / (module + ".lean")).read_bytes() != (SOURCES / (module + ".lean")).read_bytes():
                    raise ValueError(f"Fresh extraction differs from retained snapshot: {module}")
            report["fresh_extraction"] = True
        modules = MODULES
        if args.native_build:
            # Rebuild the actual two production definitions from current
            # source, rather than trusting a stale decoder .olean.
            for name in ("NativeCertifiedRequest", "NativeCertifiedGate", "NativeReceiptBinding"):
                src = ROOT / "research/verification" / (name + ".lean")
                shutil.copyfile(src, build / src.name)
                compile_lean(name)
            modules += PRODUCTION_MODULES
        for name, namespace, expected_count in modules:
            file = build / (name + ".lean")
            source = file.read_text(encoding="utf-8")
            names = [namespace + "." + n for n in re.findall(r"(?m)^theorem (\w+)", source)]
            if len(names) != expected_count:
                raise ValueError(f"Unexpected target count in {name}")
            # The generated file uses the module system; ordinary proofs do not.
            if source.startswith("-- THIS FILE WAS AUTOMATICALLY GENERATED"):
                source = source.replace("public import Aeneas\n", "public import Aeneas\npublic import ResearchAudit\npublic import NativeIntegrity\n", 1)
            else:
                source = "import ResearchAudit\nimport NativeIntegrity\n" + source
            source += "\n#auditResearch [" + ", ".join(names) + "]\n"
            source += "".join("#print axioms " + n + "\n" for n in names)
            source += "#auditNativeContracts\n"
            file.write_text(source, encoding="utf-8")
            log = compile_lean(name)
            info = audit_log(log, names, name)
            info["source_sha256"] = digest((SOURCES / file.name).read_bytes())
            report["modules"][name] = info
        check_proof_closure(report["modules"])
        report["production_packet_bridge"] = args.native_build is not None
        report["target_theorems"] = sum(m["target_theorems"] for m in report["modules"].values())
        report["status"] = "passed"
        print(f"PASS: {report['target_theorems']} target theorems; no unexpected axioms; production wire sources audited.")
        if not args.native_build:
            print("Production packet/gate bridge not checked; supply --native-build for the full audit.")
    finally:
        (output / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        print(f"Wire refinement audit failed: {exc}", file=sys.stderr)
        sys.exit(1)
