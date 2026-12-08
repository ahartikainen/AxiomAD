#!/usr/bin/env python3
"""Build and hash a release artifact from the exact clean audited checkout.

This is source/build traceability, not verified compilation or a signed
attestation. The compiler, target, external toolchain and hardware remain TCB.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from native_integrity import ROOT, RUST, CONTRACTS, REGISTRY, SCOPE, git, read, sha, source_scope, check_scope, write


def require_audited_source(report):
    if report.get("contract_integrity") != "passed" or report.get("v4_only") is not False:
        raise ValueError("a successful complete native audit is required")
    if report.get("working_tree_status") != "" or git("status", "--porcelain").strip():
        raise ValueError("provenance requires the exact clean audited checkout")
    if report.get("axiomad_revision") != git("rev-parse", "HEAD").decode().strip():
        raise ValueError("audited commit does not match build commit")
    if report.get("contract_lock_sha256") != sha(CONTRACTS.read_bytes()):
        raise ValueError("contract lock changed after audit")
    if report.get("registry_sha256") != sha(REGISTRY.read_bytes()):
        raise ValueError("registry changed after audit")
    check_scope(report["rust_scope"], source_scope())
    check_scope(read(SCOPE)["files"], source_scope())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--toolchain", help="Pinned rustup toolchain; omit for standalone Rust on PATH")
    args = parser.parse_args()
    report = read(args.report)
    require_audited_source(report)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if output.is_relative_to(ROOT):
        raise ValueError("output must be outside the audited checkout")
    prefix = ["+" + args.toolchain] if args.toolchain else []
    env = dict(os.environ)
    # Avoid accidental build overrides from a developer's shell. Repository
    # Cargo config is part of the reviewed scope; system toolchain is trusted.
    for key in list(env):
        if key in {"RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER",
                   "CARGO_BUILD_RUSTC", "CARGO_BUILD_RUSTFLAGS", "CARGO_BUILD_TARGET", "CARGO_TARGET_DIR"} or key.startswith("CARGO_PROFILE_") or key.startswith("CARGO_TARGET_"):
            env.pop(key)
    env.update(CARGO_NET_OFFLINE="true", CARGO_INCREMENTAL="0")
    rustc = subprocess.check_output(["rustc", *prefix, "-vV"], env=env, text=True)
    cargo = subprocess.check_output(["cargo", *prefix, "--version"], env=env, text=True).strip()
    target = next(line.removeprefix("host: ") for line in rustc.splitlines() if line.startswith("host: "))
    with tempfile.TemporaryDirectory(prefix="axiomad-verified-build-") as temp:
        command = ["cargo", *prefix, "build", "--release", "--locked", "--offline", "--no-default-features",
                   "--target", target, "--target-dir", temp, "--message-format=json-render-diagnostics"]
        result = subprocess.run(command, cwd=ROOT / RUST, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        (output / "cargo-build.jsonl").write_text(result.stdout, encoding="utf-8")
        (output / "cargo-build.stderr.log").write_text(result.stderr, encoding="utf-8")
        result.check_returncode()
        artifacts = {}
        for line in result.stdout.splitlines():
            record = json.loads(line)
            if record.get("reason") != "compiler-artifact" or record.get("target", {}).get("name") not in {"axiomad_v2", "axiomad-v2"}:
                continue
            for filename in record["filenames"]:
                src = Path(filename)
                if src.suffix not in {".so", ".dll", ".dylib", ".exe", ".rlib"} and filename != record.get("executable"):
                    continue
                if not src.resolve().is_relative_to(Path(temp).resolve()):
                    raise ValueError("build artifact outside isolated target directory")
                dst = output / src.name
                shutil.copy2(src, dst)
                artifacts[dst.name] = {"sha256": sha(dst.read_bytes()), "bytes": dst.stat().st_size}
        if not artifacts or not any(name.endswith((".so", ".dll", ".dylib")) for name in artifacts):
            raise ValueError("expected native library artifact missing")
    require_audited_source(report)
    write(output / "release-provenance.json", {"schema_version": 1,
          "scope": "source traceability; compiler and hardware not formally verified",
          "commit": report["axiomad_revision"], "contract_lock_sha256": report["contract_lock_sha256"],
          "audit_report_sha256": sha(args.report.read_bytes()), "rust_scope": report["rust_scope"],
          "rustc": rustc, "cargo": cargo, "target": target, "profile": "release", "features": [],
          "rustflags": "environment overrides removed; repository and toolchain configuration trusted",
          "artifacts": artifacts})


if __name__ == "__main__":
    main()
