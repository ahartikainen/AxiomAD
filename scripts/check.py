#!/usr/bin/env python3
"""Reproducible local and CI checks; standard-library Python only."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(*args: str) -> None:
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def main() -> None:
    run("lean", "--version")
    run("lake", "--no-cache", "--wfail", "build")
    run("lake", "exe", "axiomad-tests")
    run(sys.executable, "scripts/audit.py")
    run("lake", "env", "lean", "Audit.lean")
    with tempfile.TemporaryDirectory(prefix="axiomad-demo-") as directory:
        run("lake", "exe", "axiomad-demo", str(Path(directory) / "demo.adir.json"))
        run("lake", "exe", "axiomad-atlas", "2", "3", "10000", str(Path(directory) / "atlas.json"))
    run("lake", "exe", "axiomad-bench", "200", "5")
    run("lake", "exe", "axiomad-structure-bench", "16", "5")


if __name__ == "__main__":
    main()
