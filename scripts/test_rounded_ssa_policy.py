#!/usr/bin/env python3
"""Tests for the permanent scoped policy audit and fail-closed lock."""
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from types import SimpleNamespace

import run_rounded_ssa_policy as policy


class PolicyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lock, cls.scope = policy.check_inputs()

    def fixture(self, path):
        for name in set(self.lock['source_sha256']) | {str(policy.LOCK), self.lock['dependency']['path'], self.lock['dependency']['runner']}:
            dst = path / name
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(policy.ROOT / name, dst)
        return path

    def test_inventory(self):
        self.assertEqual(len(self.lock['contracts']), 90)
        self.assertEqual(len(self.lock['modules']), 90)
        self.assertEqual(self.lock['declaration_records'], 396)
        self.assertEqual(len(self.scope['public_contracts']), 3)
        self.assertFalse(self.scope['whole_group_l4'])
        self.assertFalse(self.scope['whole_library_l4'])
        self.assertFalse(self.scope['total_finite_admission'])

    def test_reject_modified_source(self):
        with TemporaryDirectory() as d:
            root = self.fixture(Path(d))
            p = next((root / policy.SOURCE).glob('*.lean'))
            p.write_bytes(p.read_bytes() + b'\n-- changed\n')
            with self.assertRaisesRegex(ValueError, 'locked source changed'):
                policy.check_inputs(root)

    def test_reject_modified_dependency(self):
        with TemporaryDirectory() as d:
            root = self.fixture(Path(d))
            p = root / self.lock['dependency']['path']
            p.write_bytes(p.read_bytes() + b'\n')
            with self.assertRaisesRegex(ValueError, 'classical dependency changed'):
                policy.check_inputs(root)

    def test_reject_incomplete_inventory(self):
        with TemporaryDirectory() as d:
            root = self.fixture(Path(d))
            next((root / policy.SOURCE).glob('*.lean')).unlink()
            with self.assertRaisesRegex(ValueError, 'source inventory mismatch'):
                policy.check_inputs(root)

    def test_reject_changed_lock_against_base(self):
        with TemporaryDirectory() as d:
            root = self.fixture(Path(d))
            def git(*args):
                subprocess.run(['git', *args], cwd=root, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            git('init'); git('add', str(policy.LOCK)); git('-c', 'user.name=Test', '-c', 'user.email=test@example.invalid', 'commit', '-m', 'lock')
            policy.compare_base('HEAD', root)
            p = root / policy.LOCK
            p.write_bytes(p.read_bytes() + b'\n')
            with self.assertRaisesRegex(ValueError, 'established rounded SSA policy lock changed'):
                policy.compare_base('HEAD', root)

    def test_reject_stale_classical_report(self):
        with TemporaryDirectory() as d:
            root = Path(d)
            classical = root / 'audit'; classical.mkdir()
            policy.write(classical / 'report.json', {'status': 'passed', 'contract_fingerprints': {}})
            with self.assertRaisesRegex(ValueError, 'fresh classical lock not reproduced'):
                policy.verify_classical(policy.ROOT, classical, self.lock)

    def test_refuse_preexisting_output(self):
        with TemporaryDirectory() as d:
            args = SimpleNamespace(output=Path(d), classical_output=None)
            with self.assertRaisesRegex(ValueError, 'directories must be fresh'):
                policy.run(args)

    def test_round145_shared_build_layout(self):
        # Match the actual fresh round-150 output: round 145 deliberately
        # compiles its modules inside round144/build.
        with TemporaryDirectory() as d:
            root = Path(d)
            classical, mathlib, alib = root / 'classical', root / 'mathlib', root / 'aeneas'
            directory = classical
            native = []
            for n, names in (
                (150, ('NativeRoundedClassical',)),
                (149, ('NativeRoundedForward', 'NativeRoundedReverse')),
                (148, ('NativeRoundedLocal',)),
                (147, ('NativeRoundedFmaSqrt',)),
                (146, ('NativeRoundedDiv',)),
                (145, ()),
                (144, ('NativeRoundedAddSub', 'NativeRoundedMul', 'RoundedHullExtraction',
                       'NativeBinary64Cells', 'ResearchAudit', 'NativeIntegrity')),
            ):
                if n != 150:
                    directory /= 'round' + str(n)
                if names:
                    build = directory / 'build'
                    build.mkdir(parents=True)
                    native.append(build)
                    for name in names:
                        (build / (name + '.olean')).touch()
            self.assertFalse((directory.parent / 'build').exists())
            alib.mkdir()
            mlib = mathlib / '.lake/build/lib/lean'
            mlib.mkdir(parents=True)
            pkg = mathlib / '.lake/packages/testpkg/.lake/build/lib/lean'
            pkg.mkdir(parents=True)
            policy.write(mathlib / 'lake-manifest.json', {'packagesDir': '.lake/packages', 'packages': [{'name': 'testpkg'}]})
            self.assertEqual(policy.native_libraries(classical, mathlib, alib), [*native, alib, mlib, pkg])
            (native[-1] / 'NativeRoundedMul.olean').unlink()
            with self.assertRaisesRegex(ValueError, 'missing fresh native compiled module: .*NativeRoundedMul.olean'):
                policy.native_libraries(classical, mathlib, alib)

    def test_legacy_tooling_only_migration(self):
        with TemporaryDirectory() as d:
            root = self.fixture(Path(d))
            p = root / policy.LOCK
            current = p.read_bytes()
            original = json.loads(current)
            original['source_sha256'].update({
                'scripts/run_rounded_ssa_policy.py': '56fd2f47cbb207ef25d41e7edd2bf11d643b2eb084a97b1da131a92cd71cd0be',
                'scripts/test_rounded_ssa_policy.py': 'eaaebaebbf87f0da371c49b601329eef33771ec2081ec475f0f7aed974b9544d',
            })
            policy.write(p, original)
            self.assertEqual(policy.sha(p.read_bytes()), policy.LEGACY_LOCK_SHA256)
            def git(*args):
                subprocess.run(['git', *args], cwd=root, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            git('init'); git('add', str(policy.LOCK)); git('-c', 'user.name=Test', '-c', 'user.email=test@example.invalid', 'commit', '-m', 'legacy lock')
            p.write_bytes(current)
            policy.compare_base('HEAD', root)
            for key in ('contracts', 'modules', 'dependency', 'source_sha256'):
                modified = json.loads(current)
                if key == 'source_sha256':
                    modified[key][str(policy.SCOPE)] = '0' * 64
                else:
                    modified[key]['unexpected'] = True
                policy.write(p, modified)
                with self.assertRaisesRegex(ValueError, 'changed outside tooling hashes'):
                    policy.compare_base('HEAD', root)
            p.write_bytes(current)
            (root / policy.TOOLING_PATHS[0]).write_text('# unreviewed runner change')
            with self.assertRaisesRegex(ValueError, 'invalid tooling lock migration'):
                policy.compare_base('HEAD', root)

    def test_failed_setup_preserves_diagnostics(self):
        with TemporaryDirectory() as d:
            root = Path(d)
            args = SimpleNamespace(output=root / 'out', classical_output=root / 'classical',
                                   aeneas=root / 'aeneas', mathlib=root / 'mathlib', nightly=root / 'nightly',
                                   aeneas_lean_lib=None, memory_mib=8192, timeout=600)
            # The output must start fresh. The fake subprocess creates the
            # dependency report but must not be allowed to fake a proof pass.
            def fake_classical(*unused, **kwargs):
                args.classical_output.mkdir()
                policy.write(args.classical_output / 'report.json', {})
            with patch.object(policy.subprocess, 'check_output', return_value='test-commit\n'), \
                    patch.object(policy.subprocess, 'run', side_effect=fake_classical), \
                    patch.object(policy, 'verify_classical', return_value={
                        'versions': {}, 'extraction': {}, 'target_theorems': 38}):
                with self.assertRaisesRegex(ValueError, 'missing fresh native library directory'):
                    policy.run(args)
            report = policy.read(args.output / 'report.json')
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual(report['modules'], {})
            self.assertEqual(report['failure']['stage'], 'native_libraries')
            self.assertIn('missing fresh native library directory', report['failure']['message'])

    def test_audit_mutations(self):
        name = 'Test.theorem'
        row = {'name': name, 'kind': 'theorem', 'unsafe': False, 'partial': False, 'levels': [], 'type': ['const', '`True', []]}
        expected = {'declarations': 1, 'local_theorems': 1, 'theorem_type_sha256': {name: policy.sha(json.dumps({'levels': [], 'type': row['type']}, sort_keys=True).encode())},
                    'declaration_sha256': {name: policy.sha(policy.canonical(row))}, 'registered_premises': {name: []}, 'axioms': {name: []}}
        def log(r=row, premise=None, axiom=None):
            return '\n'.join(['RESEARCH AUDIT: 1 declarations, 1 theorems, 0 unsafe declarations',
                              'NATIVE DECL: ' + json.dumps(r),
                              'PREMISES: ' + json.dumps({'registered': True, 'theorem': name, 'premises': premise or []}),
                              axiom or f"'{name}' does not depend on any axioms"])
        policy.audit_log(log(), expected, {})
        for key, value in (('partial', True), ('unsafe', True), ('type', ['const', '`False', []])):
            r = dict(row, **{key: value})
            with self.assertRaises(ValueError):
                policy.audit_log(log(r), expected, {})
        with self.assertRaisesRegex(ValueError, 'premise audit mismatch'):
            policy.audit_log(log(premise=[{'kind': 'proposition', 'type': 'False'}]), expected, {})
        with self.assertRaisesRegex(ValueError, 'axiom set changed'):
            policy.audit_log(log(axiom=f"'{name}' depends on axioms: [sorryAx]"), expected, {})
        with self.assertRaisesRegex(ValueError, 'missing or duplicate kernel audit'):
            policy.audit_log(log() + '\n' + log(), expected, {})


if __name__ == '__main__':
    unittest.main()
