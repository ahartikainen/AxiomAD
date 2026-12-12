#!/usr/bin/env python3
"""Check the round 150 theorem inventory, scope, and dependency bindings."""
import json
import re
import shlex
import subprocess
import sys
import unittest
from types import SimpleNamespace
from unittest.mock import patch
from tempfile import TemporaryDirectory
from pathlib import Path

from run_rounded_ssa_classical import GRAPH_LOCK, LOCK, PUBLIC, ROOT, SOURCE, TARGETS, audit_classical
from run_wire_refinement import digest
import run_rounded_ssa_policy as policy


class RoundedClassicalScope(unittest.TestCase):
    def test_exact_theorem_inventory(self):
        expected = set()
        for module, targets in TARGETS.items():
            source = (SOURCE / (module + '.lean')).read_text(encoding='utf-8')
            self.assertEqual(set(re.findall(r'(?m)^theorem (\w+)', source)), set(targets))
            expected.update('AxiomADResearch.' + module + '.' + n for n in targets)
        self.assertEqual(set(json.loads(LOCK.read_text())['contracts']), expected)
        self.assertEqual(len(expected), sum(map(len, TARGETS.values())))
        self.assertEqual(set(PUBLIC), {'NativeRoundedClassical.public_forward_classical',
                                       'NativeRoundedClassical.public_ad_classical'})

    def test_source_and_dependency_lock(self):
        sources = json.loads(LOCK.read_text())['source_sha256']
        for name, value in json.loads(GRAPH_LOCK.read_text())['source_sha256'].items():
            self.assertEqual(sources[name], value, name)
        self.assertEqual(sources[str(GRAPH_LOCK.relative_to(ROOT))], digest(GRAPH_LOCK.read_bytes()))
        for name, value in sources.items():
            self.assertEqual(digest((ROOT / name).read_bytes()), value, name)

    def test_reject_unverified_graph_dependency(self):
        with TemporaryDirectory() as temp:
            graph = Path(temp)
            for report in ({'status': 'incomplete'}, {'status': 'passed', 'contract_fingerprints': {}}):
                (graph / 'report.json').write_text(json.dumps(report))
                with self.assertRaisesRegex(ValueError, 'round 149 graph contract not reproduced'):
                    audit_classical(graph, graph, graph, graph, {}, {}, 1, 1)

    def test_scoped_l4_is_success_only(self):
        ops = json.loads((ROOT / 'research/verification/maturity.json').read_text())['operations']
        native = next(e for e in ops if e['operation'] == 'typed-ssa')['native_l4']
        self.assertFalse(native['complete'])
        scope = native['verified_scoped_paths']['bounded_rounded_ssa_success_words']
        self.assertEqual(scope['level'], 4)
        self.assertTrue(scope['complete'] and scope['success_conditional'])
        for name in ('complete_policy_admission', 'total_machine_word_policy', 'total_finite_admission'):
            self.assertFalse(scope[name])
        self.assertEqual(scope['certified_outputs'], ['value trace', 'JVP trace', 'input gradient', 'input HVP'])
        self.assertEqual(set(scope['theorems']), {'AxiomADResearch.' + n for n in PUBLIC})
        self.assertTrue(set(scope['theorems']) <= set(json.loads(LOCK.read_text())['contracts']))
        self.assertEqual(scope['proof_lock'], str(LOCK.relative_to(ROOT)))
        self.assertEqual(scope['dependency_proof_lock'], str(GRAPH_LOCK.relative_to(ROOT)))

    def test_ci_replays_and_protects_classical_contract(self):
        workflow = (ROOT / '.github/workflows/native-refinement.yml').read_text()
        # The policy CLI now runs round 150 itself, in a fresh directory,
        # before compiling any of its own modules. Do not require a second
        # expensive, independent round 150 invocation in the workflow.
        commands = [shlex.split(line) for line in workflow.replace('\\\n', ' ').splitlines()
                    if line.lstrip().startswith('python3 scripts/run_rounded_ssa_policy.py ')]
        fresh = [cmd for cmd in commands if '--output' in cmd]
        self.assertEqual(len(fresh), 1)
        for flag, value in (('--classical-output', '$RUNNER_TEMP/native-report/rounded-ssa-classical'),
                            ('--output', '$RUNNER_TEMP/native-report/rounded-ssa-policy')):
            self.assertIn(flag, fresh[0])
            self.assertEqual(fresh[0][fresh[0].index(flag) + 1], value)
        self.assertIn(['python3', 'scripts/run_rounded_ssa_policy.py', '--compare-base', '$BASE_SHA'], commands)
        self.assertIn('scripts/test_rounded_ssa_classical.py', workflow)
        self.assertIn('scripts/test_rounded_ssa_policy.py', workflow)
        self.assertIn('research/verification/rounded-ssa-classical/contracts.lock.json', workflow)
        self.assertRegex(workflow, r'(?m)^  native-refinement:\n    needs: proof-integrity$')
        lock, _ = policy.check_inputs(ROOT)
        self.assertEqual(lock['dependency']['runner'], 'scripts/run_rounded_ssa_classical.py')
        self.assertEqual(lock['dependency']['path'], str(LOCK.relative_to(ROOT)))
        self.assertEqual(lock['dependency']['sha256'], digest(LOCK.read_bytes()))
        self.assertEqual(lock['dependency']['target_theorems'], sum(map(len, TARGETS.values())))

    def test_policy_runner_requires_fresh_classical_success(self):
        # Exercise the actual policy orchestrator, replacing only the external
        # process. A failing command or an incomplete report must stop before
        # any Lean module is compiled; neither may produce a passing report.
        for failure in ('process', 'report'):
            with self.subTest(failure=failure), TemporaryDirectory() as temp:
                root = Path(temp)
                args = SimpleNamespace(output=root / 'policy', classical_output=root / 'classical',
                                       aeneas=root / 'aeneas', mathlib=root / 'mathlib',
                                       nightly=root / 'nightly', aeneas_lean_lib=None,
                                       memory_mib=8192, timeout=600)

                def external(command, **kwargs):
                    if failure == 'process':
                        raise subprocess.CalledProcessError(1, command)
                    args.classical_output.mkdir()
                    (args.classical_output / 'report.json').write_text(json.dumps({'status': 'incomplete'}))

                with patch.object(policy.subprocess, 'check_output', return_value='test-commit\n'), \
                        patch.object(policy.subprocess, 'run', side_effect=external) as run:
                    if failure == 'process':
                        with self.assertRaises(subprocess.CalledProcessError):
                            policy.run(args, ROOT)
                    else:
                        with self.assertRaisesRegex(ValueError, 'fresh classical lock not reproduced'):
                            policy.run(args, ROOT)
                run.assert_called_once()
                command = run.call_args.args[0]
                self.assertEqual(command[:2], [sys.executable, str(ROOT / 'scripts/run_rounded_ssa_classical.py')])
                self.assertEqual(command[command.index('--output') + 1], str(args.classical_output.resolve()))
                self.assertNotIn('--bootstrap-lock', command)
                self.assertTrue(run.call_args.kwargs['check'])
                report = json.loads((args.output / 'report.json').read_text())
                self.assertEqual(report['status'], 'incomplete')
                self.assertEqual(report['modules'], {})


if __name__ == '__main__':
    unittest.main()
