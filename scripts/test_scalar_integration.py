#!/usr/bin/env python3
"""Fail-closed tests for the scoped rounded SSA evidence review."""
from __future__ import annotations

import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import time
import unittest
from unittest.mock import patch

import check_scalar_integration as review
import proof_batch as batch
import proof_batch_resume as resume


class ScalarClosureTests(unittest.TestCase):
    def test_manifest_replays_winners_in_one_locked_classical_environment(self):
        _, old, _, _ = batch.load_manifest('research/proof-batches/l4-scalar-integration-04.json')
        _, new, order, _ = batch.load_manifest(review.MANIFEST)
        self.assertEqual(len(old), 77)
        self.assertEqual(len(new), 91)
        for pid, p in old.items():
            q = new[pid]
            self.assertEqual(q['support'], review.PROFILE)
            self.assertEqual(len(q['candidates']), 1)
            self.assertIn(q['candidates'][0], p['candidates'])
            self.assertEqual({k: v for k, v in p.items() if k not in ('support', 'candidates')},
                             {k: v for k, v in q.items() if k not in ('support', 'candidates')})
        self.assertEqual(set(new[review.GATE]['depends_on']), set(new) - {review.GATE})
        shards = batch.partition(new, order, set(order), 16)
        occupied = [s for s in shards if s['problems']]
        self.assertEqual(len(occupied), 1)
        self.assertTrue(occupied[0]['needs_native'])
        self.assertEqual(occupied[0]['problems'][-1], review.GATE)
        scope = review.read_json(batch.ROOT / review.SCOPE)
        self.assertEqual({p for ids in scope['closure_groups'].values() for p in ids}, set(new) - set(old) - {review.GATE})
        self.assertEqual(scope['certification'], 'candidate_only')
        self.assertFalse(scope['whole_library_l4'])

    def test_classical_support_profile_fails_closed(self):
        self.assertEqual(batch.SUPPORT[review.PROFILE], ('run_rounded_ssa_classical.py', 'rounded-ssa-classical'))
        with TemporaryDirectory() as temp:
            root = Path(temp)
            args = SimpleNamespace(mathlib=root, aeneas=root, nightly=root, memory_mib=1024)
            env = {'LEAN_PATH': 'unchanged'}
            with patch.object(batch, 'run_step', return_value=True) as step:
                with self.assertRaisesRegex(ValueError, 'replay failed'):
                    batch.prepare_support(review.PROFILE, root, root, env, args, time.monotonic()+1)
            command = step.call_args.args[0]
            self.assertTrue(command[1].endswith('/scripts/run_rounded_ssa_classical.py'))
            self.assertNotIn('--bootstrap-lock', command)
            self.assertEqual(env['LEAN_PATH'], 'unchanged')
            self.assertFalse((root / 'support' / review.PROFILE / 'completed.json').exists())

    def test_support_receipt_binds_report_and_lock(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            lock = root / 'research/verification/rounded-ssa-classical/contracts.lock.json'
            lock.parent.mkdir(parents=True)
            data = {'contracts': {'N.theorem': 'hash'}}
            batch.write_json(lock, data)
            folder = root / 'results/support' / review.PROFILE
            (folder / 'audit').mkdir(parents=True)
            report = folder / 'audit/report.json'
            record = {'status': 'passed', 'contract_fingerprints': data,
                      'target_theorems': 1, 'public_theorem_extra_premises': 0}
            batch.write_json(report, record)
            completion = {'status': 'passed', 'profile': review.PROFILE, 'target_theorems': 1,
                          'lock_sha256': batch.file_sha(lock), 'report_sha256': batch.file_sha(report)}
            batch.write_json(folder / 'completed.json', completion)
            summary = {'support': {review.PROFILE: 'passed'}}
            self.assertEqual(review.verify_support(root, root / 'results', summary, review.PROFILE)['target_theorems'], 1)
            record['public_theorem_extra_premises'] = 1
            batch.write_json(report, record)
            with self.assertRaisesRegex(ValueError, 'report hash mismatch'):
                review.verify_support(root, root / 'results', summary, review.PROFILE)
            completion['report_sha256'] = batch.file_sha(report)
            batch.write_json(folder / 'completed.json', completion)
            with self.assertRaisesRegex(ValueError, 'premise audit'):
                review.verify_support(root, root / 'results', summary, review.PROFILE)

    def test_public_contract_requires_exact_binders_and_references(self):
        body = ['const', '`Aeneas.Std.WP.spec', []]
        code = ['forall', 'Lean.BinderInfo.default', ['const', '`AxiomADResearch.NativeRoundedForward.Code', []], body]
        typ = ['forall', 'Lean.BinderInfo.default', ['const', '`AxiomADResearch.NativeRoundedForward.Inputs', []], code]
        declaration = {'type': typ, 'type_references': ['reference']}
        review.verify_public_type(declaration, ['reference'])
        with self.assertRaisesRegex(ValueError, 'missing public contract reference'):
            review.verify_public_type(declaration, ['other'])
        extra = copy.deepcopy(declaration)
        extra['type'][3][3] = ['forall', 'Lean.BinderInfo.default', ['const', '`True', []], body]
        with self.assertRaisesRegex(ValueError, 'additional public premise'):
            review.verify_public_type(extra, ['reference'])

    def test_winner_source_and_log_must_match(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            template = root / 'T.lean.in'
            template.write_text('theorem test : True := by\n  {{PROOF}}\n')
            candidate = {'id': 'simple', 'tactics': 'trivial'}
            p = {'id': 'p', 'module': 'T', 'template': 'T.lean.in', 'theorems': ['test'],
                 'depends_on': [], 'candidates': [candidate]}
            shard = root / 'results'
            path = shard / 'problems/p/001-simple'
            path.mkdir(parents=True)
            src = resume.current_source(p, candidate, root)
            (path / 'T.lean').write_bytes(src)
            (path / 'audited.lean.txt').write_bytes(batch.instrument(src, p['theorems'], native_contracts=True))
            log = path / 'lean.log'
            log.write_bytes(b'fixture log')
            decl = {'name': 'test', 'levels': [], 'type': ['const', '`True', []]}
            audit = {'kernel_declarations': [decl], 'unsafe': 0, 'compiler_generated_partial': [], 'axioms': {'test': []}}
            batch.write_json(path / 'kernel-audit.json', audit)
            winner = {'id': 'simple', 'candidate': candidate, 'status': 'proved', 'path': 'problems/p/001-simple',
                      'steps': [{'status': 'passed', 'returncode': 0, 'log_sha256': batch.file_sha(log)}],
                      'source_sha256': batch.sha(src), 'axioms': audit['axioms'],
                      'theorem_type_sha256': {'test': batch.sha(json.dumps({k: decl[k] for k in ('levels', 'type')}, sort_keys=True).encode())}}
            row = {'status': 'proved', 'winner': 'simple', 'winner_path': winner['path'], 'attempts': [winner]}
            for f, data in ((path/'attempt.json', winner), (path.parent/'solution.json', winner),
                            (path.parent/'problem.json', p), (path.parent/'result.json', row)):
                batch.write_json(f, data)
            # This mock stands in for parsing a successful kernel log only in
            # the unit fixture. The real verifier always parses the raw log.
            with patch.object(batch, 'audit_log', return_value=audit):
                self.assertEqual(review.verify_winner(root, shard, p, row, path)[0], src)
                (path / 'T.lean').write_bytes(src + b'\n')
                with self.assertRaisesRegex(ValueError, 'winner source mismatch'):
                    review.verify_winner(root, shard, p, row, path)
                (path / 'T.lean').write_bytes(src)
                log.write_bytes(b'changed log')
                with self.assertRaisesRegex(ValueError, 'winner Lean command mismatch'):
                    review.verify_winner(root, shard, p, row, path)


if __name__ == '__main__':
    unittest.main()
