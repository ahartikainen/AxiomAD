#!/usr/bin/env python3
"""Exercise the shared DAG scheduler and real Lean kernel audit command."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from run_research_audit import ROOT, instrument, run_dag, run_one


def case(name, theorem, deps=()):
    return {"file": name + ".lean", "id": name.lower(), "theorems": [theorem],
            "dependencies": list(deps), "operations": []}


class ResearchAuditTests(unittest.TestCase):
    def test_instrument_header(self):
        self.assertTrue(instrument(b"module\npublic import Lean\n", ["foo"]).startswith(
            b"module\nimport ResearchAudit\npublic import Lean\n"))
        self.assertTrue(instrument(b"import Lean\n", ["foo"]).startswith(b"import ResearchAudit\n"))

    def test_schedule_and_block(self):
        a, b, c = case("A", "a"), case("B", "b", ["A.lean"]), case("C", "c")
        seen = []

        def execute(c, _remaining):
            seen.append(c["id"])
            return {"status": "proof_failed" if c["id"] == "a" else "passed"}

        results = run_dag([a, b, c], execute, 1)
        self.assertEqual(seen, ["a", "c"])
        self.assertEqual([r["status"] for r in results], ["proof_failed", "blocked", "passed"])

    def test_kernel_and_dependency(self):
        # These tiny fixtures require Lean itself, not Mathlib.
        with tempfile.TemporaryDirectory() as temp:
            build = Path(temp)
            env = dict(os.environ, LEAN_PATH=str(build))
            audit = build / "ResearchAudit.lean"
            audit.write_bytes((ROOT / "scripts/ResearchAudit.lean").read_bytes())
            subprocess.run(["lean", "-DwarningAsError=true", f"--root={build}", "-o",
                            str(audit.with_suffix(".olean")), str(audit)], env=env,
                           check=True, timeout=60, cwd=build)
            a = case("Good", "good")
            b = case("Dependent", "dependent", ["Good.lean"])
            c = case("Bad", "registered")
            d = case("NotTheorem", "notThm")
            e = case("NotLocal", "good", ["Good.lean"])
            sources = {
                "Good.lean": b"module\npublic import Lean\npublic section\nprivate theorem helper : True := trivial\ntheorem good : True := helper\n",
                "Dependent.lean": b"module\npublic import Good\npublic section\ntheorem dependent : True := good\n",
                "Bad.lean": b"import Lean\nprivate axiom unused : False\ntheorem registered : True := trivial\n",
                "NotTheorem.lean": b"import Lean\ndef notThm : Nat := 0\n",
                "NotLocal.lean": b"module\npublic import Good\npublic section\ntheorem own : True := good\n",
            }
            results = run_dag([a, b, c, d, e], lambda item, _: run_one(
                item, sources, build, env, build, 60), 1)
            self.assertEqual([r["status"] for r in results],
                             ["passed", "passed", "proof_failed", "proof_failed", "proof_failed"])
            self.assertEqual(results[0]["local_audit"]["theorems"], 2)
            self.assertTrue(any("helper" in n for n in results[0]["unregistered_theorems"]))
            self.assertIn("unexpected axioms", (build / "bad.log").read_text())
            self.assertIn("not a theorem", (build / "nottheorem.log").read_text())
            self.assertIn("not local", (build / "notlocal.log").read_text())


if __name__ == "__main__":
    unittest.main()
