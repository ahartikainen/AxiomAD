#!/usr/bin/env python3
"""Audit every public theorem in the AxiomAD library using Lean's kernel output."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
THEOREM = re.compile(r"^(?:@\[[^]]+\]\s*)?theorem\s+([A-Za-z0-9_'.]+)\b")
NAMESPACE = re.compile(r"^namespace\s+([A-Za-z0-9_'.]+)\s*$")
END = re.compile(r"^end(?:\s+([A-Za-z0-9_'.]+))?\s*$")


def theorem_names() -> list[str]:
    names = []
    for path in sorted((ROOT / "AxiomAD").glob("*.lean")):
        scopes: list[str] = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if match := NAMESPACE.match(line):
                scopes.append(match[1])
            elif match := END.match(line):
                if not scopes or (match[1] and scopes[-1] != match[1]):
                    raise RuntimeError(f"Unrecognized scope in {path}: {line}")
                scopes.pop()
            elif match := THEOREM.match(line):
                names.append(".".join([*scopes, match[1]]))
        if scopes:
            raise RuntimeError(f"Unclosed namespace in {path}")
    if len(names) != len(set(names)) or not names:
        raise RuntimeError("Invalid theorem list")
    return names


def main() -> None:
    names = theorem_names()
    with tempfile.TemporaryDirectory(prefix="axiomad-audit-") as temp:
        file = Path(temp) / "Audit.lean"
        file.write_text(
            "import AxiomAD\n" + "\n".join(f"#print axioms {n}" for n in names) + "\n",
            encoding="utf-8",
        )
        result = subprocess.run(
            ["lake", "env", "lean", str(file)], cwd=ROOT, text=True,
            capture_output=True, check=False,
        )
    print(result.stdout, end="")
    if result.stderr:
        print(result.stderr, end="")
    result.check_returncode()
    found = {}
    for name, axioms in re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", result.stdout
    ):
        found[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", result.stdout):
        found[name] = set()
    if set(found) != set(names):
        raise RuntimeError(f"Audit coverage mismatch: missing={set(names)-set(found)}, extra={set(found)-set(names)}")
    unexpected = {name: ax - ALLOW for name, ax in found.items() if ax - ALLOW}
    if unexpected:
        raise RuntimeError(f"Unexpected axioms: {unexpected}")
    print(f"PASS: {len(names)} public theorems audited; zero unexpected axioms.")


if __name__ == "__main__":
    main()
