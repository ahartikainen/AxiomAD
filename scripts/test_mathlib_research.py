#!/usr/bin/env python3
"""Offline unit tests for the CI research harness (not Mathlib proof tests)."""

import csv
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from run_mathlib_research import (ROOT, check_axioms, load_cases, run_case,
                                  write_operation_report, write_report)


class ResearchHarnessTests(unittest.TestCase):
    def test_manifest(self):
        self.assertGreater(len(load_cases(ROOT / "research/mathlib")), 0)

    def test_audit_success_and_missing(self):
        output = "'Foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        output += "'Bar' does not depend on any axioms\n"
        found, missing, bad = check_axioms(output, ["Foo", "Bar", "Baz"])
        self.assertEqual(found["Bar"], [])
        self.assertEqual(missing, ["Baz"])
        self.assertFalse(bad)

    def test_unexpected_axiom(self):
        _, missing, bad = check_axioms("'Foo' depends on axioms: [sorryAx, propext]", ["Foo"])
        self.assertFalse(missing)
        self.assertEqual(bad, {"Foo": ["sorryAx"]})

    def test_operation_coverage_is_case_based(self):
        directory = ROOT / "research/mathlib"
        all_cases = load_cases(directory)
        # Only two cases attempted, both associated with exp; one failed.
        results = [{**all_cases[0], "status": "passed"},
                   {**all_cases[2], "status": "proof_failed"}]
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            coverage = write_operation_report(directory, output, all_cases, results)
            with (output / "operation-coverage.csv").open(newline="", encoding="utf-8") as f:
                rows = {r["operation"]: r for r in csv.DictReader(f)}
            self.assertEqual(len(rows), 101)
            self.assertEqual(rows["exp"]["case_status"], "some_passed_some_failed")
            self.assertEqual(rows["exp"]["attempted_cases"], "2")
            self.assertEqual(rows["sqrt"]["case_status"], "not_selected")
            self.assertEqual(rows["integrate_ode_rk45"]["case_status"], "not_selected")
            self.assertEqual(coverage["associated_operations"], 101)
            self.assertTrue(all(int(row["registered_cases"]) > 0 for row in rows.values()))
            self.assertGreater(coverage["associated_operations"], coverage["attempted_operations"])
            self.assertEqual(coverage["operations_with_passed_case"], 3)

    def test_independent_results_and_reports(self):
        directory = ROOT / "research/mathlib"
        case = load_cases(directory)[0]
        name = case["theorems"][0]
        variants = [
            (0, f"'{name}' depends on axioms: [propext]", "passed"),
            (0, f"'{name}' depends on axioms: [sorryAx]", "audit_failed"),
            (0, "", "audit_failed"),
            (1, "error: unknown identifier", "proof_failed"),
        ]
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            results = []
            for i, (code, text, expected) in enumerate(variants):
                current = {**case, "id": f"{case['id']}-{i}"}
                with patch("run_mathlib_research.subprocess.run") as run:
                    run.return_value = subprocess.CompletedProcess([], code, stdout=text.encode())
                    result = run_case(current, directory, output, output, output, 10)
                    self.assertEqual(result["status"], expected)
                    self.assertEqual((output / result["log"]).read_text(), text)
                    results.append(result)
            with patch("run_mathlib_research.subprocess.run", side_effect=subprocess.TimeoutExpired([], 1)):
                result = run_case(case, directory, output, output, output, 1)
                self.assertEqual(result["status"], "timeout")
            metadata = {"axiomad_revision": "test", "mathlib_revision": "test", "lean_version": "test"}
            self.assertEqual(write_report(output, metadata, results), 1)
            self.assertIn("1/4 cases passed", (output / "report.md").read_text())
            self.assertEqual(write_report(output, metadata, results[:1]), 0)


if __name__ == "__main__":
    unittest.main()
