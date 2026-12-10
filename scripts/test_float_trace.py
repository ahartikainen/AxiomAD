#!/usr/bin/env python3
"""Independent oracle regression and maturity registry consistency checks."""

from fractions import Fraction
import json
import hashlib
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

    def test_exact_negation_scope_is_separate_from_whole_group(self):
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        native = ops['neg']['native_l4']
        path = native['verified_scoped_paths']['exact_scalar_negation_words']
        self.assertEqual(path['level'], 4)
        self.assertTrue(path['complete'] and path['total_finite_admission'])
        self.assertTrue(path['fail_closed_nonfinite'])
        self.assertEqual(path['absolute_error'], 0)
        self.assertFalse(native['complete'])
        self.assertTrue((ROOT / path['rust_source']).is_file())
        self.assertTrue((ROOT / path['audit']).is_file())
        self.assertTrue((ROOT / path['proof_lock']).is_file())
        lock = json.loads((ROOT / path['proof_lock']).read_text())
        self.assertTrue(set(path['theorems']) <= set(lock['contracts']))

    def test_round92_scoped_exact_policy(self):
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        operations = {'add', 'sub', 'mul', 'square', 'reciprocal', 'div'}
        for name in operations:
            native = ops[name]['native_l4']
            path = native['verified_scoped_paths'][f'bounded_exact_{name}_jet_words']
            self.assertEqual(path['level'], 4)
            self.assertTrue(path['complete'] and path['complete_policy_admission'])
            self.assertTrue(path['total_machine_word_policy'] and path['fail_closed_nonfinite'])
            self.assertFalse(path['total_finite_admission'])
            self.assertFalse(native['complete'])
            self.assertEqual(path['absolute_error'], 0)
            self.assertTrue((ROOT / path['rust_source']).is_file())
            self.assertTrue((ROOT / path['audit']).is_file())
            lock = json.loads((ROOT / path['proof_lock']).read_text())
            base = (ROOT / path['dependency_proof_lock']).read_bytes()
            self.assertEqual(lock['round91_lock_sha256'], hashlib.sha256(base).hexdigest())
            self.assertEqual(len(json.loads(base)['contracts']), 62)
            self.assertEqual(len(lock['contracts']), 34)
            self.assertTrue(set(path['theorems']) <= set(lock['contracts']))

    def test_round108_exact_ordered_sum_scope(self):
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        native = ops['sum']['native_l4']
        path = native['verified_scoped_paths']['bounded_exact_ordered_sum_jet_words']
        self.assertEqual(path['level'], 4)
        self.assertFalse(native['complete'])
        self.assertTrue(path['complete'] and path['complete_policy_admission'])
        self.assertTrue(path['total_machine_word_policy'] and path['fail_closed_nonfinite'])
        self.assertFalse(path['total_finite_admission'])
        self.assertEqual(path['absolute_error'], 0)
        self.assertEqual(path['audit_arguments'], ['--sum'])
        lock = json.loads((ROOT / path['proof_lock']).read_text())
        self.assertEqual(len(lock['contracts']), 17)
        self.assertTrue(set(path['theorems']) <= set(lock['contracts']))
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        self.assertTrue((ROOT / path['rust_source']).is_file())
        self.assertTrue((ROOT / path['audit']).is_file())

    def test_round109_exact_ordered_dot_scope(self):
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        native = ops['linear']['native_l4']
        path = native['verified_scoped_paths']['bounded_exact_ordered_dot_jet_words']
        self.assertEqual(path['level'], 4)
        self.assertFalse(native['complete'])
        self.assertTrue(path['complete'] and path['complete_policy_admission'])
        self.assertTrue(path['total_machine_word_policy'] and path['fail_closed_nonfinite'])
        self.assertFalse(path['total_finite_admission'])
        self.assertEqual(path['absolute_error'], 0)
        self.assertEqual(path['audit_arguments'], ['--sum', '--dot'])
        lock = json.loads((ROOT / path['proof_lock']).read_text())
        self.assertEqual(len(lock['contracts']), 22)
        self.assertTrue(set(path['theorems']) <= set(lock['contracts']))
        self.assertIn(path['dependency_proof_lock'], lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        self.assertTrue((ROOT / path['rust_source']).is_file())
        self.assertTrue((ROOT / path['audit']).is_file())

    def test_round110_exact_matvec_row_scope(self):
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        native = ops['linear']['native_l4']
        path = native['verified_scoped_paths']['bounded_exact_matvec_row_jet_words']
        self.assertEqual(path['level'], 4)
        self.assertFalse(native['complete'])
        self.assertTrue(path['complete'] and path['complete_policy_admission'])
        self.assertTrue(path['total_machine_word_policy'] and path['fail_closed_nonfinite'])
        self.assertFalse(path['total_finite_admission'])
        self.assertEqual(path['exact_outputs'], ['value', 'directional derivative'])
        self.assertEqual(path['absolute_error'], 0)
        self.assertEqual(path['audit_arguments'], ['--sum', '--dot', '--matvec'])
        lock = json.loads((ROOT / path['proof_lock']).read_text())
        self.assertEqual(len(lock['contracts']), 15)
        self.assertTrue(set(path['theorems']) <= set(lock['contracts']))
        self.assertIn(path['dependency_proof_lock'], lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        self.assertTrue((ROOT / path['rust_source']).is_file())
        self.assertTrue((ROOT / path['audit']).is_file())

    def test_round111_112_exact_matvec_pullback_and_hvp_scopes(self):
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        native = ops['linear']['native_l4']
        self.assertFalse(native['complete'])
        cases = (
            ('bounded_exact_matvec_pullback_words', 24, ['VJP coordinate'],
             ['--sum', '--dot', '--matvec', '--pullback']),
            ('bounded_exact_matvec_fixed_seed_hvp_words', 9,
             ['VJP coordinate', 'HVP coordinate'],
             ['--sum', '--dot', '--matvec', '--pullback', '--matvec-hvp']),
        )
        for name, count, outputs, args in cases:
            with self.subTest(name=name):
                path = native['verified_scoped_paths'][name]
                self.assertEqual(path['level'], 4)
                self.assertTrue(path['complete'] and path['complete_policy_admission'])
                self.assertTrue(path['total_machine_word_policy'] and path['fail_closed_nonfinite'])
                self.assertFalse(path['total_finite_admission'])
                self.assertEqual(path['exact_outputs'], outputs)
                self.assertEqual(path['absolute_error'], 0)
                self.assertEqual(path['audit_arguments'], args)
                lock = json.loads((ROOT / path['proof_lock']).read_text())
                self.assertEqual(len(lock['contracts']), count)
                self.assertTrue(set(path['theorems']) <= set(lock['contracts']))
                self.assertIn(path['dependency_proof_lock'], lock['source_sha256'])
                for name, digest in lock['source_sha256'].items():
                    self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
                self.assertTrue((ROOT / path['rust_source']).is_file())
                self.assertTrue((ROOT / path['audit']).is_file())

    def test_round113_115_exact_matvec_composition_scopes(self):
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        native = ops['linear']['native_l4']
        self.assertFalse(native['complete'])
        args = ['--sum', '--dot', '--matvec', '--pullback', '--matvec-hvp']
        cases = (
            ('bounded_exact_matvec_all_words', 10,
             ['value array', 'JVP array', 'VJP array', 'fixed-seed HVP array'], '--matvec-all'),
            ('bounded_exact_matvec_binary_graph_words', 7,
             ['value', 'directional derivative'], '--matvec-graph'),
            ('bounded_exact_matvec_dynamic_pullback_words', 25,
             ['VJP coordinate', 'directional pullback coordinate'], '--matvec-dynamic'),
        )
        for name, count, outputs, arg in cases:
            args.append(arg)
            with self.subTest(name=name):
                path = native['verified_scoped_paths'][name]
                self.assertEqual(path['level'], 4)
                self.assertTrue(path['complete'] and path['complete_policy_admission'])
                self.assertTrue(path['total_machine_word_policy'] and path['fail_closed_nonfinite'])
                self.assertFalse(path['total_finite_admission'])
                self.assertEqual(path['exact_outputs'], outputs)
                self.assertEqual(path['absolute_error'], 0)
                self.assertEqual(path['audit_arguments'], args)
                lock = json.loads((ROOT / path['proof_lock']).read_text())
                self.assertEqual(len(lock['contracts']), count)
                self.assertTrue(set(path['theorems']) <= set(lock['contracts']))
                self.assertIn(path['dependency_proof_lock'], lock['source_sha256'])
                for name, digest in lock['source_sha256'].items():
                    self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
                self.assertTrue((ROOT / path['rust_source']).is_file())
                self.assertTrue((ROOT / path['audit']).is_file())

    def test_round116_117_exact_ssa_scopes(self):
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        cases = (
            ('linear', 'bounded_exact_matvec_active_all_words', 10,
             ['value array', 'JVP array', 'VJP array', 'directional pullback array'],
             '--matvec-active-all'),
            ('typed-ssa', 'bounded_exact_ssa_forward_words', 17,
             ['value trace', 'JVP trace'], '--ssa-forward'),
        )
        args = ['--sum', '--dot', '--matvec', '--pullback', '--matvec-hvp',
                '--matvec-all', '--matvec-graph', '--matvec-dynamic']
        for group, name, count, outputs, arg in cases:
            args.append(arg)
            with self.subTest(name=name):
                native = ops[group]['native_l4']
                self.assertFalse(native['complete'])
                path = native['verified_scoped_paths'][name]
                self.assertEqual(path['level'], 4)
                self.assertTrue(path['complete'] and path['complete_policy_admission'])
                self.assertTrue(path['total_machine_word_policy'] and path['fail_closed_nonfinite'])
                self.assertFalse(path['total_finite_admission'])
                self.assertEqual(path['exact_outputs'], outputs)
                self.assertEqual(path['absolute_error'], 0)
                self.assertEqual(path['audit_arguments'], args)
                lock = json.loads((ROOT / path['proof_lock']).read_text())
                self.assertEqual(len(lock['contracts']), count)
                self.assertTrue(set(path['theorems']) <= set(lock['contracts']))
                self.assertIn(path['dependency_proof_lock'], lock['source_sha256'])
                for name, digest in lock['source_sha256'].items():
                    self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
                self.assertTrue((ROOT / path['rust_source']).is_file())
                self.assertTrue((ROOT / path['audit']).is_file())

    def test_round121_reverse_ssa_lock(self):
        from run_exact_ssa_post import STAGES
        stage = STAGES[0]
        lock = json.loads((ROOT / 'research/verification/exact-ssa-reverse/contracts.lock.json').read_text())
        self.assertEqual(len(lock['contracts']), 18)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in stage[4].items() for theorem in names})
        self.assertIn('research/verification/exact-ssa/contracts.lock.json', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)

    def test_round122_ssa_seeds_lock(self):
        from run_exact_ssa_post import STAGES
        stage = STAGES[1]
        lock = json.loads((ROOT / 'research/verification/exact-ssa-seeds/contracts.lock.json').read_text())
        self.assertEqual(len(lock['contracts']), 11)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in stage[4].items() for theorem in names})
        self.assertIn('research/verification/exact-ssa-reverse/contracts.lock.json', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)

    def test_round123_ssa_transpose_lock(self):
        from run_exact_ssa_post import STAGES
        stage = STAGES[2]
        lock = json.loads((ROOT / 'research/verification/exact-ssa-transpose/contracts.lock.json').read_text())
        self.assertEqual(len(lock['contracts']), 8)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in stage[4].items() for theorem in names})
        self.assertIn('research/verification/exact-ssa-seeds/contracts.lock.json', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)

    def test_round124_ssa_classical_scope(self):
        from run_exact_ssa_post import STAGES
        stage = STAGES[3]
        lock = json.loads((ROOT / 'research/verification/exact-ssa-classical/contracts.lock.json').read_text())
        self.assertEqual(len(lock['contracts']), 13)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in stage[4].items() for theorem in names})
        self.assertIn('research/verification/exact-ssa-transpose/contracts.lock.json', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        ops = json.loads((ROOT / 'research/verification/maturity.json').read_text())['operations']
        native = next(e for e in ops if e['operation'] == 'typed-ssa')['native_l4']
        path = native['verified_scoped_paths']['bounded_exact_ssa_ad_words']
        self.assertFalse(native['complete'])
        self.assertEqual(path['level'], 4)
        self.assertTrue(path['complete'] and path['complete_policy_admission'])
        self.assertEqual(path['absolute_error'], 0)
        self.assertEqual(path['exact_outputs'], ['value trace', 'JVP trace', 'input gradient', 'input HVP'])
        self.assertTrue(set(path['theorems']) <= set(lock['contracts']))
        self.assertEqual(path['audit_arguments'][-4:], ['--ssa-reverse', '--ssa-seeds', '--ssa-transpose', '--ssa-classical'])

    def test_round125_matvec_ssa_wrapper_lock(self):
        from run_exact_ssa_post import MATRIX_STAGE
        lock = json.loads((ROOT / 'research/verification/exact-matvec-ssa/contracts.lock.json').read_text())
        self.assertEqual(len(lock['contracts']), 13)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in MATRIX_STAGE[4].items() for theorem in names})
        self.assertIn('research/verification/exact-ssa-seeds/contracts.lock.json', lock['source_sha256'])
        self.assertIn('research/verification/exact-matvec-ssa/ExactMatvecSsa.lean', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)

    def test_round126_127_matvec_ssa_classical_scope(self):
        from run_exact_matvec_ssa_classical import STAGE
        lock = json.loads((ROOT / 'research/verification/exact-matvec-ssa-classical/contracts.lock.json').read_text())
        self.assertEqual(len(lock['contracts']), 16)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in STAGE[4].items() for theorem in names})
        for dependency in ('exact-matvec-ssa', 'exact-ssa-classical'):
            self.assertIn(f'research/verification/{dependency}/contracts.lock.json', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        ops = json.loads((ROOT / 'research/verification/maturity.json').read_text())['operations']
        native = next(e for e in ops if e['operation'] == 'linear')['native_l4']
        path = native['verified_scoped_paths']['bounded_exact_matvec_ssa_ad_words']
        self.assertFalse(native['complete'])
        self.assertEqual(path['level'], 4)
        self.assertTrue(path['complete'] and path['complete_policy_admission'])
        self.assertEqual(path['absolute_error'], 0)
        self.assertTrue(set(path['theorems']) <= set(lock['contracts']))
        self.assertEqual(path['audit_arguments'][-2:], ['--matvec-ssa-wrapper', '--matvec-ssa-classical'])

    def test_round128_130_extended_extraction(self):
        from run_exact_ssa_extended import SOURCES, SNAPSHOTS, split_blocks
        header, blocks = split_blocks((SOURCES / 'ExactSsaExtended.lean').read_text())
        self.assertEqual(len(blocks), 40)
        self.assertEqual(sum('::exact_ssa_extended::' in key for key in blocks), 31)
        self.assertEqual(sum('::exact_negation::' in key for key in blocks), 9)
        self.assertIn('public import ExactMatvecSsa', header)
        self.assertIn('public import ExactExtendedArithmetic', header)
        for directory, module in SNAPSHOTS:
            _, previous = split_blocks((ROOT / 'research/verification' / directory / (module + '.lean')).read_text())
            self.assertFalse(previous.keys() & blocks.keys())

    def test_round128_130_ordered_edge_lock(self):
        from run_exact_ssa_extended import SOURCES, STAGE
        lock = json.loads((SOURCES / 'contracts.lock.json').read_text())
        self.assertEqual(len(lock['contracts']), 8)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in STAGE[4].items() for theorem in names})
        for dependency in ('exact-ssa-reverse', 'exact-negation', 'exact-extended-arithmetic'):
            self.assertIn(f'research/verification/{dependency}/contracts.lock.json', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)

    def test_round131_133_extended_native_admission_lock(self):
        from run_exact_ssa_extended_native import LOCK, STAGE
        lock = json.loads(LOCK.read_text())
        self.assertEqual(len(lock['contracts']), 31)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in STAGE[4].items() for theorem in names})
        for dependency in ('exact-ssa-extended', 'exact-extended-arithmetic'):
            self.assertIn(f'research/verification/{dependency}/contracts.lock.json', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        self.assertIn('--ssa-extended-native', (ROOT / '.github/workflows/native-refinement.yml').read_text())

    def test_round134_extended_calculus_lock(self):
        from run_exact_ssa_extended_calculus import LOCK, STAGE
        lock = json.loads(LOCK.read_text())
        self.assertEqual(len(lock['contracts']), 8)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in STAGE[4].items() for theorem in names})
        for dependency in ('exact-ssa-extended-native', 'exact-ssa-transpose'):
            self.assertIn(f'research/verification/{dependency}/contracts.lock.json', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        self.assertIn('--ssa-extended-calculus', (ROOT / '.github/workflows/native-refinement.yml').read_text())

    def test_round135_extended_classical_scope(self):
        from run_exact_ssa_extended_classical import LOCK, STAGE
        lock = json.loads(LOCK.read_text())
        self.assertEqual(len(lock['contracts']), 42)
        self.assertEqual(set(lock['contracts']), {
            'AxiomADResearch.' + module + '.' + theorem
            for module, names in STAGE[4].items() for theorem in names})
        for dependency in ('exact-ssa-extended-native', 'exact-ssa-extended-calculus', 'exact-ssa-transpose'):
            self.assertIn(f'research/verification/{dependency}/contracts.lock.json', lock['source_sha256'])
        for name, digest in lock['source_sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        ops = json.loads((ROOT / 'research/verification/maturity.json').read_text())['operations']
        native = next(e for e in ops if e['operation'] == 'typed-ssa')['native_l4']
        path = native['verified_scoped_paths']['bounded_exact_ssa_extended_ad_words']
        self.assertFalse(native['complete'])
        self.assertEqual(path['level'], 4)
        self.assertTrue(path['complete'] and path['complete_policy_admission'])
        self.assertFalse(path['total_finite_admission'])
        self.assertEqual(path['absolute_error'], 0)
        self.assertEqual(path['exact_outputs'], ['value trace', 'JVP trace', 'input gradient', 'input HVP'])
        self.assertEqual(path['theorems'], ['AxiomADResearch.NativeExactSsaExtendedClassical.classical_complete'])
        self.assertTrue(set(path['theorems']) <= set(lock['contracts']))
        self.assertEqual(path['audit_arguments'][-5:], ['--ssa-extended-extraction', '--ssa-extended-edges', '--ssa-extended-native', '--ssa-extended-calculus', '--ssa-extended-classical'])
        self.assertIn('--ssa-extended-classical', (ROOT / '.github/workflows/native-refinement.yml').read_text())

    def test_round136_v4_source_reconciliation(self):
        for directory in ('v4-arithmetic', 'v4-negation-graph'):
            lock = json.loads((ROOT / 'research/verification' / directory / 'contracts.lock.json').read_text())
            for name, digest in lock['source_sha256'].items():
                self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)

    def test_round137_140_scope_and_sources(self):
        from run_rounded_ssa import MATRIX, INTERVAL, MATRIX_LOCK, INTERVAL_LOCK
        for stage, lock_path in ((MATRIX, MATRIX_LOCK), (INTERVAL, INTERVAL_LOCK)):
            lock = json.loads(lock_path.read_text())
            self.assertEqual(set(lock['contracts']), {
                'AxiomADResearch.' + module + '.' + theorem
                for module, names in stage[4].items() for theorem in names})
            for name, digest in lock['source_sha256'].items():
                self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        maturity = (ROOT / 'research/verification/maturity.json').read_text()
        # Round 150 registers the successful-result rounded path separately;
        # the earlier interval-only contracts alone did not justify it.
        registry = json.loads(maturity)['operations']
        scoped = next(e for e in registry if e['operation'] == 'typed-ssa')['native_l4']
        self.assertFalse(scoped['complete'])
        path = scoped['verified_scoped_paths']['bounded_rounded_ssa_success_words']
        self.assertTrue(path['success_conditional'])
        self.assertFalse(path['complete_policy_admission'])
        self.assertNotIn('exact_matvec_ssa_extended_ad', maturity)
        workflow = (ROOT / '.github/workflows/native-refinement.yml').read_text()
        self.assertIn('--matvec-ssa-extended --rounded-ssa', workflow)
        self.assertIn('check_rounded_ssa.py', workflow)

    def test_round70_l3_floor(self):
        # Freeze the milestone, not the size of the registry: future entries
        # may start below L3, but these scoped groups must not silently regress.
        names = {'neg', 'square', 'exp', 'log', 'reciprocal', 'softplus',
                 'sigmoid', 'linear', 'sum', 'gather', 'scatter',
                 'triangular-solve', 'add', 'mul', 'sub', 'div', 'fma',
                 'sqrt', 'normal_lpdf', 'cauchy_lpdf', 'lognormal_lpdf',
                 'logistic_lpdf', 'float-cast', 'integer-arithmetic',
                 'categorical-index', 'boolean-select', 'typed-ssa',
                 'memory-arena', 'bernoulli_logit_lpmf', 'poisson_log_lpmf',
                 'fixed_data_folding', 'simd_lanes', 'gamma_lpdf', 'beta_lpdf',
                 'gamma-family', 'incomplete-gamma', 'incomplete-beta',
                 'gaussian-cdf-inverse-erf', 'bessel-j-i-k'}
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        self.assertTrue(names <= set(ops))
        for name in names:
            self.assertGreaterEqual(ops[name]['verified_reference_level'], 3, name)

    def test_round70_l3_evidence(self):
        cases = {c['id']: c for c in json.loads(
            (ROOT / 'research/mathlib/cases.json').read_text())['cases']}
        native = json.loads((ROOT / 'research/verification/native-registry.json').read_text())
        native_theorems = {f"{m['namespace']}.{t}" for m in native['modules']
                           for t in m.get('theorems', [])}
        ops = {e['operation']: e for e in json.loads(
            (ROOT / 'research/verification/maturity.json').read_text())['operations']}
        promoted = {'sub', 'div', 'sqrt', 'cauchy_lpdf', 'lognormal_lpdf',
                    'logistic_lpdf', 'bernoulli_logit_lpmf', 'poisson_log_lpmf',
                    'gamma_lpdf', 'beta_lpdf', 'fixed_data_folding', 'simd_lanes'}
        for name in promoted:
            entry = ops[name]
            self.assertGreaterEqual(entry['verified_reference_level'], 3, name)
            evidence = entry['l3_evidence']
            self.assertTrue(evidence['scope'] and evidence['theorems'], name)
            if evidence['kind'] == 'native-certificate':
                self.assertTrue(set(evidence['theorems']) <= native_theorems, name)
            else:
                self.assertEqual(evidence['kind'], 'reference')
                self.assertTrue(evidence['cases'], name)
                self.assertTrue(set(evidence['cases']) <= set(entry['research_cases']), name)
                theorems = {t for c in evidence['cases'] for t in cases[c]['theorems']}
                self.assertTrue(set(evidence['theorems']) <= theorems, name)
                self.assertTrue(all(name in cases[c]['operations'] for c in evidence['cases']))


if __name__ == '__main__':
    unittest.main()
