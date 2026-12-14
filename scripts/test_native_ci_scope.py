#!/usr/bin/env python3
"""Exercise scheduling against actual Git trees, not a path-list mock alone."""

import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import native_ci_scope as scope


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.git('init', '-q')
        self.git('config', 'user.name', 'Fixture')
        self.git('config', 'user.email', 'fixture@example.invalid')
        self.put('research/l4-campaign/staged.rs', 'original staged\n')
        self.put('research/proof-batches/current.txt', 'old\n')
        self.put('research/runtime/rust/src/rounded_ssa.rs', 'certified\n')
        self.put('research/verification/rounded-ssa-policy/contracts.lock.json', '{}\n')
        self.put('.github/workflows/native-refinement.yml', 'original workflow\n')
        self.base = self.commit()

    def git(self, *args):
        return subprocess.check_output(['git', *args], cwd=self.root,
                                       stderr=subprocess.PIPE).decode().strip()

    def put(self, path, text):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding='utf-8')

    def commit(self):
        self.git('add', '-A')
        self.git('commit', '-qm', 'Fixture')
        return self.git('rev-parse', 'HEAD')

    def result(self, head, event='push', base=None):
        return scope.decide(self.root, event, self.base if base is None else base, head)

    def test_staged_only_push_and_pr(self):
        self.put('research/l4-campaign/staged.rs', 'new staged\n')
        self.put('research/proof-batches/current.txt', 'current\n')
        head = self.commit()
        for event in ('push', 'pull_request'):
            self.assertFalse(self.result(head, event)[0])
        self.assertTrue(self.result(head, 'workflow_dispatch')[0])

    def test_certified_source_always_requires_full_audit(self):
        self.put('research/runtime/rust/src/rounded_ssa.rs', 'changed\n')
        self.put('research/l4-campaign/staged.rs', 'new staged\n')
        self.assertTrue(self.result(self.commit())[0])

    def test_unknown_paths_require_full_audit(self):
        for path in ('research/verification/rounded-ssa-policy/contracts.lock.json',
                     'lean-toolchain', 'Cargo.toml', 'AxiomAD/Graph.lean',
                     'scripts/run_native_refinement.py', 'future/file.rs',
                     'research/l4-campaign-other/file.rs'):
            with self.subTest(path=path):
                self.git('reset', '--hard', self.base)
                self.put(path, 'changed\n')
                self.assertTrue(self.result(self.commit())[0])

    def test_proof_batch_zip_tooling_only(self):
        for path in scope.BATCH_ONLY:
            self.put(path.decode(), 'collector only\n')
        self.assertFalse(self.result(self.commit())[0])

    def test_workflow_and_gate_edits_are_protected(self):
        for path in ('.github/workflows/native-refinement.yml',
                     'scripts/native_ci_scope.py', 'scripts/test_native_ci_scope.py'):
            with self.subTest(path=path):
                self.git('reset', '--hard', self.base)
                self.put(path, 'other edit\n')
                self.assertTrue(self.result(self.commit())[0])

    def test_delete_and_rename_out_of_production(self):
        source = 'research/runtime/rust/src/rounded_ssa.rs'
        self.git('mv', source, 'research/l4-campaign/moved.rs')
        self.assertTrue(self.result(self.commit())[0])
        self.git('reset', '--hard', self.base)
        (self.root / source).unlink()
        self.assertTrue(self.result(self.commit())[0])

    def test_full_diff_not_limited_to_first_300_paths(self):
        for index in range(310):
            self.put(f'research/l4-campaign/{index:03d}.txt', 'staged\n')
        self.put('zz-protected.txt', 'protected\n')
        head = self.commit()
        self.assertEqual(len(scope.changes(self.root, self.base, head)), 311)
        self.assertTrue(self.result(head)[0])

    def test_missing_invalid_empty_and_wrong_head(self):
        self.assertTrue(self.result(self.base)[0])
        for base in ('', '0' * 40, '1' * 40, 'HEAD'):
            self.assertTrue(self.result(self.base, base=base)[0])
        self.assertTrue(self.result('2' * 40)[0])
        self.assertTrue(self.result(self.base, 'other')[0])
        with patch.object(scope, 'git', side_effect=subprocess.TimeoutExpired('git', 30)):
            self.assertTrue(self.result(self.base)[0])

    def test_divergent_force_push_requires_full_audit(self):
        self.put('research/l4-campaign/staged.rs', 'first branch\n')
        old = self.commit()
        self.git('reset', '--hard', self.base)
        self.put('research/l4-campaign/staged.rs', 'second branch\n')
        self.assertTrue(self.result(self.commit(), base=old)[0])

    def test_exact_migration_and_later_edits(self):
        # Simulate the pinned old/new workflow pair. Future legitimate edits
        # to the actual workflow must not break this scheduling unit test.
        old_hash = self.git('rev-parse', 'HEAD:' + scope.WORKFLOW.decode())
        self.put(scope.WORKFLOW.decode(), 'reviewed scheduling migration\n')
        new_hash = self.git('hash-object', scope.WORKFLOW.decode())
        self.put('scripts/native_ci_scope.py', 'gate\n')
        self.put('scripts/test_native_ci_scope.py', 'tests\n')
        self.put('research/l4-campaign/staged.rs', 'staged together\n')
        installed = self.commit()
        self.assertTrue(self.result(installed)[0])  # wrong old workflow
        with patch.multiple(scope, INSTALL_OLD=old_hash, INSTALL_NEW=new_hash):
            self.assertFalse(self.result(installed)[0])
            self.put('research/runtime/rust/src/rounded_ssa.rs', 'modified\n')
            self.assertTrue(self.result(self.commit())[0])
            self.git('reset', '--hard', installed)
            self.put('scripts/native_ci_scope.py', 'later edit\n')
            self.assertTrue(self.result(self.commit(), base=installed)[0])
            self.git('reset', '--hard', installed)
            self.put(scope.WORKFLOW.decode(), 'wrong new workflow\n')
            self.assertTrue(self.result(self.commit())[0])


if __name__ == '__main__':
    unittest.main()
