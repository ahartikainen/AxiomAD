#!/usr/bin/env python3
"""Test presentation without contacting GitHub or altering proof evidence."""

import json
import tempfile
import unittest
from pathlib import Path

from render_actions_summary import render


class SummaryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.collection = dict(batch_id='fixture', proof_batch_status='passed',
                               counts=dict(proved=2, check_passed=10, failed=0,
                                           blocked=0, not_run=0, running=0),
                               expected_shards=list(range(12)), collected_shards=list(range(12)),
                               missing_shards=[], all_shards_collected=True)
        self.url = 'https://github.com/owner/repo/actions/runs/10/artifacts/20'

    def put(self, name, data):
        (self.root / name).write_text(json.dumps(data), encoding='utf-8')

    def result(self, **overrides):
        self.put('collection.json', self.collection)
        kwargs = dict(solve='success', collect='success', upload='success',
                      finalize='success', artifact_url=self.url)
        return render(self.root, **(kwargs | overrides))

    def test_success_is_one_compact_summary(self):
        output = self.result()
        self.assertIn('**Passed**', output)
        self.assertIn('12/12 targets passed', output)
        self.assertIn('12/12 shards', output)
        self.assertIn(f'[Download combined ZIP]({self.url})', output)
        self.assertEqual(output.count('## '), 1)
        self.assertNotIn('```json', output)
        self.assertLess(len(output), 600)

    def test_failed_proof_is_visible_even_with_verified_zip(self):
        self.collection['proof_batch_status'] = 'failed'
        self.collection['counts'].update(check_passed=9, failed=1)
        self.put('combined-summary.json', {'batches': [{'problems': {'broken': {'status': 'failed'}}}]})
        output = self.result(solve='failure')
        self.assertIn('**Attention needed**', output)
        self.assertIn('1 failed', output)
        self.assertIn('`broken` — failed', output)
        self.assertIn('replacement verified', output)

    def test_missing_shard_is_not_success(self):
        self.collection.update(collected_shards=list(range(11)), missing_shards=[11], all_shards_collected=False)
        output = self.result()
        self.assertIn('**Attention needed**', output)
        self.assertIn('Missing shards: 11', output)

    def test_upload_or_finalization_failure_not_success(self):
        for overrides in ({'upload': 'failure', 'finalize': 'skipped'}, {'finalize': 'failure'},
                          {'solve': 'failure'}, {'collect': 'failure'}):
            with self.subTest(overrides=overrides):
                output = self.result(**overrides)
                self.assertIn('**Attention needed**', output)
                if 'finalize' in overrides:
                    self.assertNotIn('replacement verified', output)

    def test_no_collection(self):
        output = render(self.root, solve='failure', collect='failure', upload='skipped',
                        finalize='skipped', artifact_url='')
        self.assertIn('no collection report', output)
        self.assertIn('retained shard artifacts', output)

    def test_large_failure_list_is_bounded(self):
        self.collection['counts'].update(check_passed=0, failed=10)
        self.put('combined-summary.json', {'batches': [{'problems': {
            f'broken-{i}': {'status': 'failed'} for i in range(10)}}]})
        output = self.result(solve='failure')
        self.assertIn('2 more in combined evidence', output)
        self.assertNotIn('`broken-9`', output)

    def test_optional_timing(self):
        self.put('workflow-timing.json', {'solve_wall_seconds': 150, 'all_expected_solve_timings_complete': True})
        self.assertIn('2.5 min.', self.result())
        self.put('workflow-timing.json', {'solve_wall_seconds': 150, 'all_expected_solve_timings_complete': False})
        self.assertNotIn('Solve wall time', self.result())


if __name__ == '__main__':
    unittest.main()
