#!/usr/bin/env python3
"""Independent oracle regression and maturity registry consistency checks."""

from fractions import Fraction
import json
from pathlib import Path
import tempfile
import unittest

from check_float_trace import check_file, check_row, pow2, round_rne

ROOT = Path(__file__).resolve().parents[1]


class FloatTraceTests(unittest.TestCase):
    def test_ties_to_even(self):
        self.assertEqual(round_rne(32, 1 + pow2(-24)), 0x3f800000)
        self.assertEqual(round_rne(32, 1 + 3 * pow2(-24)), 0x3f800002)
        self.assertEqual(round_rne(64, 1 + pow2(-53)), 0x3ff0000000000000)

    def test_subnormal_and_underflow(self):
        self.assertEqual(round_rne(32, pow2(-150)), 0)
        self.assertEqual(round_rne(32, -pow2(-150)), 0x80000000)
        self.assertEqual(round_rne(32, 3 * pow2(-150)), 2)
        self.assertEqual(round_rne(64, pow2(-1074)), 1)

    def test_overflow_midpoint(self):
        self.assertEqual(round_rne(32, pow2(128) - pow2(104)), 0x7f7fffff)
        self.assertEqual(round_rne(32, pow2(128) - pow2(103)), 0x7f800000)

    def test_signed_zeros_and_invalid_division(self):
        self.assertTrue(check_row(32, 'mul', 0x80000000, 0x3f800000, 0, 0x80000000))
        self.assertFalse(check_row(32, 'mul', 0x80000000, 0x3f800000, 0, 0))
        self.assertTrue(check_row(64, 'div', 0, 0, 0, 0x7ff8000000000000))

    def test_sqrt_and_wrong_neighbor(self):
        self.assertTrue(check_row(32, 'sqrt', 0x40800000, 0, 0, 0x40000000))
        self.assertFalse(check_row(32, 'sqrt', 0x40800000, 0, 0, 0x40000001))
        self.assertEqual(round_rne(32, Fraction(1, 3)), 0x3eaaaaab)

    def test_corrupted_trace_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'trace.csv'
            path.write_text('bits,op,a,b,c,out\n32,add,1065353216,1065353216,0,1073741824\n')
            self.assertTrue(check_file(path)['passed'])
            path.write_text(path.read_text().replace('1073741824', '1065353216'))
            self.assertFalse(check_file(path)['passed'])

    def test_empty_trace_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'trace.csv'
            path.write_text('bits,op,a,b,c,out\n')
            with self.assertRaisesRegex(ValueError, 'empty trace'):
                check_file(path)


class MaturityRegistryTests(unittest.TestCase):
    def test_evidence_and_scope(self):
        cases = {c['id'] for c in json.loads((ROOT / 'research/mathlib/cases.json').read_text())['cases']}
        reg = json.loads((ROOT / 'research/verification/maturity.json').read_text())
        self.assertEqual(reg['schema_version'], 1)
        names = set()
        for entry in reg['operations']:
            self.assertNotIn(entry['operation'], names)
            names.add(entry['operation'])
            self.assertTrue(entry['scope'] and entry['remaining'] and entry['native_status'])
            self.assertTrue(set(entry['research_cases']) <= cases)
            self.assertTrue(0 <= entry['verified_reference_level'] <= 3)
        self.assertTrue({'neg','square','exp','log','reciprocal','softplus','sigmoid',
                         'linear','add','mul','sum','gather','scatter','triangular-solve'} <= names)


if __name__ == '__main__':
    unittest.main()
