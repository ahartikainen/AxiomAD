"""Regression tests for the read-only agent task selector."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import agent_tasks as a


class AgentTaskTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = a.load_plan()
        cls.catalog = a.read_json(a.CATALOG)
        cls.tasks = a.validate_catalog(cls.catalog, cls.plan)

    def test_real_inventory(self):
        self.assertGreaterEqual(len(self.plan["items"]), 1341)
        self.assertFalse(self.plan["whole_library_l4"])
        self.assertEqual(self.plan["native_obligations_closed_by_this_plan"], 0)
        self.assertIn("closure09-audit", self.tasks)

    def test_selection_and_waiting(self):
        queue = a.task_queue(self.tasks, [], [])
        self.assertEqual(queue[0]["id"], "closure09-audit")
        self.assertEqual(queue[0]["status"], "candidate")
        self.assertEqual({r["id"]: r["status"] for r in queue}["extrema-native-adapter"], "waiting")

    def test_reserved_and_reviewed(self):
        queue = a.task_queue(self.tasks, ["closure09-audit", "extrema-spec"], ["scope-census"])
        states = {r["id"]: r["status"] for r in queue}
        self.assertEqual(states["closure09-audit"], "reviewed")
        self.assertEqual(states["scope-census"], "reserved")
        self.assertEqual(states["extrema-native-adapter"], "candidate")
        self.assertEqual(states["extrema-classical-bridge"], "waiting")
        self.assertFalse(self.plan["whole_library_l4"])

    def test_bad_state(self):
        for reviewed, reserved in (
            (["unknown"], []),
            (["closure09-audit"], ["closure09-audit"]),
            (["closure09-audit", "closure09-audit"], []),
            (["extrema-classical-bridge"], []),
        ):
            with self.subTest(reviewed=reviewed, reserved=reserved):
                with self.assertRaises(ValueError):
                    a.task_queue(self.tasks, reviewed, reserved)

    def test_unknown_obligation(self):
        data = copy.deepcopy(self.catalog)
        data["tasks"][0]["obligation_ids"].append("invented")
        with self.assertRaisesRegex(ValueError, "unknown obligations"):
            a.validate_catalog(data, self.plan)

    def test_cycle(self):
        data = copy.deepcopy(self.catalog)
        data["tasks"][0]["depends_on"].append("extrema-native-adapter")
        with self.assertRaisesRegex(ValueError, "cyclic"):
            a.validate_catalog(data, self.plan)

    def test_unknown_task_dependency(self):
        data = copy.deepcopy(self.catalog)
        data["tasks"][0]["depends_on"].append("invented")
        with self.assertRaisesRegex(ValueError, "unknown tasks"):
            a.validate_catalog(data, self.plan)

    def test_invalid_path(self):
        data = copy.deepcopy(self.catalog)
        data["tasks"][0]["source_paths"].append("../outside")
        with self.assertRaisesRegex(ValueError, "relative path"):
            a.validate_catalog(data, self.plan)

    def test_duplicate_task(self):
        data = copy.deepcopy(self.catalog)
        data["tasks"].append(copy.deepcopy(data["tasks"][0]))
        with self.assertRaisesRegex(ValueError, "duplicate task"):
            a.validate_catalog(data, self.plan)

    def test_invalid_validation_mode(self):
        data = copy.deepcopy(self.catalog)
        data["tasks"][0]["validation"]["mode"] = "skip"
        with self.assertRaisesRegex(ValueError, "validation mode"):
            a.validate_catalog(data, self.plan)

    def test_live_drift_refuses_next(self):
        # Synthetic review fixture: not a real live review or proof receipt.
        rows = json.loads((a.CAMPAIGN / "historical-obligations.json").read_bytes())
        rows[0]["contract"] += " Fixture contract drift."
        report = {"integrity_status": "passed", "certification": "planning_only",
                  "whole_library_l4": False, "scope_items": rows}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "live.json"
            path.write_text(json.dumps(report), encoding="utf-8")
            self.assertTrue(a.load_plan(path)["changed_contracts"])
            result = subprocess.run(
                [sys.executable, str(a.ROOT / "scripts/agent_tasks.py"),
                 "--live", str(path), "next"],
                capture_output=True, text=True, check=False,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("inventory drift", result.stderr)

    def test_inventory_page(self):
        page = a.inventory(self.plan, "operation:min:", None, None, 2, 0)
        self.assertEqual(page["matching"], 7)
        self.assertEqual(len(page["items"]), 2)
        self.assertTrue(all(r["status"] == "scope_closure_open" for r in page["items"]))
        next_page = a.inventory(self.plan, "operation:min:", None, None, 2, 2)
        self.assertNotEqual(page["items"], next_page["items"])

    def test_detail_keeps_contracts(self):
        items = {r["id"]: r for r in self.plan["items"]}
        detail = a.task_detail(self.tasks["extrema-spec"], items)
        self.assertEqual(len(detail["mapped_obligations"]), 4)
        self.assertTrue(all(r["contract"] for r in detail["mapped_obligations"]))
        self.assertTrue(all(r["status"] == "scope_closure_open" for r in detail["mapped_obligations"]))


if __name__ == "__main__":
    unittest.main()
