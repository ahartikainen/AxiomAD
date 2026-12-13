#!/usr/bin/env python3
"""Tests for the verification gate, independent of external tool installation."""
import json
from pathlib import Path
import tempfile
import unittest

import native_integrity as gate
import run_native_mutations as mutations
from types import SimpleNamespace


def row(name, module, kind, refs=(), body=None, typ=None):
    return {"name": name, "module": module, "kind": kind, "levels": [],
            "type": typ or ["type", name], "body": body, "unsafe": False,
            "partial": False, "references": list(refs), "type_references": list(refs)}


class Fingerprints(unittest.TestCase):
    def setUp(self):
        self.registry = {"modules": [{"kind": "native", "namespace": "N", "theorems": ["contract"]}],
                         "algorithms": [{"generated_symbol": "native_guards.f", "theorem": "N.contract"}]}
        self.rows = {x["name"]: x for x in [
            row("N.contract", "P.lean", "theorem", ["native_guards.f", "N.spec"]),
            row("N.spec", "P.lean", "definition", ["N.helper"], body=["lt"]),
            row("N.helper", "Model.lean", "definition", ["Nat"], body=["one"]),
            row("native_guards.f", "NativeGuards.lean", "definition", ["Nat"], body=["implementation"]),
        ]}
        self.baseline = self.fingerprint()

    def fingerprint(self):
        return gate.fingerprints(self.rows, self.registry, full=True)

    def test_impl_body_changes_are_not_spec_changes(self):
        self.rows["native_guards.f"]["body"] = ["new implementation"]
        self.rows["native_guards.f"]["references"].append("new_runtime_helper")
        self.assertEqual(self.baseline, self.fingerprint())

    def test_proof_term_changes_are_not_spec_changes(self):
        self.rows["N.contract"]["proof_references"] = ["different_proof"]
        self.assertEqual(self.baseline, self.fingerprint())
        self.assertIn("different_proof", gate.proof_dependencies(self.rows, ["N.contract"])["N.contract"]["external"])

    def test_weakening_theorem_detected(self):
        self.rows["N.contract"]["type"] = ["True"]
        self.assertNotEqual(self.baseline, self.fingerprint())
        with self.assertRaises(ValueError):
            gate.compare_append_only(self.baseline, self.fingerprint())

    def test_transitive_spec_change_detected(self):
        self.rows["N.helper"]["body"] = ["zero"]
        self.assertNotEqual(self.baseline, self.fingerprint())

    def test_dangling_contract_rejected(self):
        self.rows["N.contract"]["type_references"] = ["N.spec"]
        with self.assertRaises(ValueError):
            self.fingerprint()

    def test_signature_change_detected(self):
        self.rows["native_guards.f"]["type"] = ["different argument"]
        self.assertNotEqual(self.baseline, self.fingerprint())

    def test_inductive_constructor_change_detected(self):
        self.rows["N.helper"] = row("N.helper", "Model.lean", "inductive", ["N.ctor"], body=["ctor"])
        self.rows["N.ctor"] = row("N.ctor", "Model.lean", "constructor", ["N.helper"], typ=["Nat"])
        before = self.fingerprint()
        self.rows["N.ctor"]["type"] = ["Bool"]
        self.assertNotEqual(before, self.fingerprint())

    def test_removal_or_rewrite_cannot_be_hidden_by_append(self):
        with self.assertRaises(ValueError):
            gate.compare_append_only(self.baseline, {"other": {}})
        gate.compare_append_only(self.baseline, {**self.baseline, "other": {}})
        with self.assertRaises(ValueError):
            gate.compare_append_only(self.baseline, {**self.baseline, "other": {}}, exact=True)

    def test_references_order_irrelevant(self):
        self.rows["N.contract"]["references"].reverse()
        self.assertEqual(self.baseline, self.fingerprint())

    def test_unregistered_generated_dependency_is_locked(self):
        self.rows["N.spec"]["references"].append("native_guards.LIMIT")
        self.rows["native_guards.LIMIT"] = row("native_guards.LIMIT", "NativeGuards.lean", "definition", body=[100])
        before = self.fingerprint()
        self.rows["native_guards.LIMIT"]["body"] = [101]
        self.assertNotEqual(before, self.fingerprint())


class Evidence(unittest.TestCase):
    def test_scope_add_remove_edit(self):
        gate.check_scope({"a": "x"}, {"a": "x"})
        for changed in ({}, {"a": "y"}, {"a": "x", "b": "z"}):
            with self.assertRaises(ValueError):
                gate.check_scope({"a": "x"}, changed)

    def test_missing_declaration_log_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            output = Path(d)
            (output / "proof.log").write_text("no records\n")
            case = {"file": "P.lean", "status": "passed", "log": "proof.log", "local_audit": {"declarations": 1}}
            with self.assertRaises(ValueError):
                gate.parse_declarations([case], output)
            (output / "proof.log").write_text("NATIVE DECL: " + json.dumps({"name": "one"}) + "\n")
            self.assertIn("one", gate.parse_declarations([case], output))
            case["status"] = "timeout"
            with self.assertRaises(ValueError):
                gate.parse_declarations([case], output)

    def test_duplicate_declarations_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            output = Path(d)
            (output / "proof.log").write_text('NATIVE DECL: {"name":"one"}\n' * 2)
            case = {"file": "P.lean", "status": "passed", "log": "proof.log", "local_audit": {"declarations": 2}}
            with self.assertRaises(ValueError):
                gate.parse_declarations([case], output)

    def test_registry_matches_current_callers(self):
        gate.check_caller_inventory(gate.load_registry())

    def test_actual_scope_is_locked(self):
        gate.check_scope(gate.read(gate.SCOPE)["files"], gate.source_scope())

    def test_unreviewed_caller_removal(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            source = root / gate.RUST / "src" / "caller.rs"
            source.parent.mkdir(parents=True)
            source.write_text("fn run() { f(); }")
            registry = {"algorithms": [{"id": "f", "rust_symbol": "f", "callers": [source.relative_to(root).as_posix()]}]}
            gate.check_caller_inventory(registry, root)
            source.write_text("fn run() {}")
            with self.assertRaises(ValueError):
                gate.check_caller_inventory(registry, root)

    def test_scope_includes_new_untracked_files(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            p = root / gate.RUST / "src" / "added.rs"
            p.parent.mkdir(parents=True)
            p.write_text("fn added() {}")
            import subprocess
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            self.assertIn(p.relative_to(root).as_posix(), gate.source_scope(root))


class MutationClassification(unittest.TestCase):
    def test_positive_control_requires_full_audit(self):
        registry = {"modules": [{"file": "NativeV4Admission.lean"},
                                {"file": "NativeArithmeticTrace.lean", "full_only": True}]}
        self.assertTrue(mutations.requires_full_audit(None, True, registry))
        self.assertFalse(mutations.requires_full_audit("prior_reference_spec", False, registry))
        self.assertTrue(mutations.requires_full_audit("certify_trace_row_spec", False, registry))

    def test_positive_control_requires_complete_passing_report(self):
        with tempfile.TemporaryDirectory() as d:
            output = Path(d)
            run = SimpleNamespace(returncode=0)
            self.assertFalse(mutations.classify(run, output, None, True))
            for report, expected in (
                ({"v4_only": True, "contract_integrity": "passed"}, False),
                ({"contract_integrity": "passed"}, False),
                ({"v4_only": False, "contract_integrity": "failed"}, False),
                ({"v4_only": False, "contract_integrity": "passed"}, True),
            ):
                gate.write(output / "results.json", report)
                self.assertEqual(mutations.classify(run, output, None, True), expected)
            self.assertFalse(mutations.classify(SimpleNamespace(returncode=1), output, None, True))

    def fixture(self, output, line, generated="passed"):
        (output / "sources").mkdir(exist_ok=True)
        module = "NativeV4SlotBinding.lean"
        (output / "sources" / module).write_text(
            "import NativeV4ArenaLoop\n\nprivate theorem bind_loop_spec : True := by\n  trivial\n\ntheorem other : True := by\n  trivial\n")
        gate.write(output / "results.json", {"cases": [
            {"file": "NativeGuards.lean", "status": generated},
            {"file": module, "status": "proof_failed", "log": "proof.log"},
        ]})
        (output / "proof.log").write_text(f"{module}:{line}:2: error: test failure\n")
        return mutations.classify(SimpleNamespace(returncode=1), output, "bind_loop_spec", False)

    def test_error_in_private_loop_is_detected(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertTrue(self.fixture(Path(d), 6))

    def test_unrelated_theorem_error_is_not_a_kill(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertFalse(self.fixture(Path(d), 9))

    def test_failed_generated_module_is_not_a_kill(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertFalse(self.fixture(Path(d), 6, "proof_failed"))


if __name__ == "__main__":
    unittest.main()
