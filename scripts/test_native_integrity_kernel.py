#!/usr/bin/env python3
"""Exercise the integrity policy with actual elaborated Lean declarations."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from native_integrity import fingerprints, parse_declarations
from run_research_audit import ROOT, pinned_lean_env, run_one

REGISTRY = {"modules": [{"kind": "native", "namespace": "Fixture", "theorems": ["contract"]}],
            "algorithms": []}


class KernelFingerprint(unittest.TestCase):
    def test_kernel_types_and_transitive_specs(self):
        baseline = """namespace Fixture
        def helper (n : Nat) : Prop := n < 3
        def spec (n : Nat) : Prop := helper n
        theorem contract (n : Nat) (h : n < 3) : spec n := h
        end Fixture
        """
        variants = {
            "baseline": baseline,
            "style": baseline.replace("(n : Nat) (h : n < 3) : spec n := h", "(x : Nat) (hx : x < 3) : spec x := by exact hx"),
            "weaken_spec": baseline.replace("n < 3\n", "n ≤ 3\n", 1).replace(": spec n := h", ": spec n := Nat.le_of_lt h"),
            "weaken_theorem": baseline.replace(": spec n := h", ": True := True.intro").replace("(h : n < 3)", "(_h : n < 3)"),
            "add_premise": baseline.replace("(h : n < 3) : spec n := h", "(h : n < 3) (_ : False) : spec n := h"),
        }
        with tempfile.TemporaryDirectory(prefix="axiomad-integrity-test-") as temp:
            build = Path(temp)
            env = pinned_lean_env(LEAN_PATH=str(build))
            for name in ("ResearchAudit.lean", "NativeIntegrity.lean"):
                path = build / name
                path.write_bytes((ROOT / "scripts" / name).read_bytes())
                subprocess.run(["lean", "-DwarningAsError=true", f"--root={build}", "-o", str(path.with_suffix(".olean")), str(path)],
                               cwd=build, env=env, check=True, timeout=60)
            reports = {}
            for label, src in variants.items():
                out = build / label
                out.mkdir()
                case = {"file": "Fixture.lean", "id": "fixture", "theorems": ["Fixture.contract"], "dependencies": []}
                result = run_one(case, {"Fixture.lean": src.encode()}, build, env, out, 60, native_contracts=True)
                self.assertEqual(result["status"], "passed", (out / "fixture.log").read_text())
                reports[label] = fingerprints(parse_declarations([result], out), REGISTRY, full=True)
            self.assertEqual(reports["baseline"], reports["style"])
            for label in ("weaken_spec", "weaken_theorem", "add_premise"):
                self.assertNotEqual(reports["baseline"], reports[label], label)


if __name__ == "__main__":
    unittest.main()
