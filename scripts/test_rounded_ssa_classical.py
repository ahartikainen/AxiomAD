#!/usr/bin/env python3
"""Check the round 150 theorem inventory, scope, and dependency bindings."""
import json
import re
import unittest
from tempfile import TemporaryDirectory
from pathlib import Path

from run_rounded_ssa_classical import GRAPH_LOCK, LOCK, PUBLIC, ROOT, SOURCE, TARGETS, audit_classical
from run_wire_refinement import digest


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
        self.assertIn('scripts/run_rounded_ssa_classical.py', workflow)
        self.assertIn('scripts/test_rounded_ssa_classical.py', workflow)
        self.assertIn('research/verification/rounded-ssa-classical/contracts.lock.json', workflow)


if __name__ == '__main__':
    unittest.main()
