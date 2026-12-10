"""Check the opt-in extended matrix classical proof inventory and CLI gates."""
import re
import subprocess
import sys
import unittest
from pathlib import Path

from run_exact_matvec_ssa_extended_classical import MODULE, SOURCES, STAGE


class ExtendedMatrixClassicalTests(unittest.TestCase):
    def test_inventory(self):
        source = (SOURCES / (MODULE + '.lean')).read_text(encoding='utf-8')
        self.assertEqual(set(re.findall(r'(?m)^theorem (\w+)', source)), set(STAGE[4][MODULE]))
        self.assertEqual(len(STAGE[4][MODULE]), 12)
        self.assertEqual(STAGE[5], (MODULE + '.classical_complete',))
        self.assertIsNone(re.search(r'(?m)^\s*(?:sorry|admit|axiom)\b', source))

    def assert_cli_rejection(self, flag, expected):
        script = Path(__file__).with_name('run_exact_arithmetic.py')
        command = [sys.executable, str(script), '--mathlib', '.', '--aeneas', '.',
                   '--nightly', '.', '--output', '.', flag]
        result = subprocess.run(command, capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(expected, result.stderr)

    def test_requires_wrapper_audit(self):
        self.assert_cli_rejection('--matvec-ssa-extended-classical',
                                  '--matvec-ssa-extended-classical requires --matvec-ssa-extended')

    def test_requires_explicit_audit_before_bootstrap(self):
        self.assert_cli_rejection('--bootstrap-matvec-ssa-extended-classical-lock',
                                  '--bootstrap-matvec-ssa-extended-classical-lock requires --matvec-ssa-extended-classical')
