#!/usr/bin/env python3
"""Check census invariants and fail closed on stale or unreviewed labels."""

import json
from pathlib import Path
import shutil
import tempfile
import unittest

from build_implementation_inventory import ROOT, inventory


class InventoryTests(unittest.TestCase):
    def test_registered_labels_covered_once(self):
        rows, summary = inventory()
        self.assertEqual(len(rows), len({r['operation'] for r in rows}))
        self.assertEqual(len(rows), summary['operation_labels'])
        self.assertEqual(sum(summary['after'].values()), len(rows))
        self.assertTrue(all(r['proof_case_count'] > 0 and r['registered_proof_scopes'] for r in rows))
        for label in ('lambert_w0', 'lambert_wm1', 'hypergeometric_2F1', 'owens_t',
                      'log_sum_exp', 'softmax', 'log_mix', 'log_diff_exp'):
            self.assertNotIn(label, summary['priority_one_missing'])
            self.assertEqual(next(r['after'] for r in rows if r['operation'] == label), 'bounded')
        self.assertEqual(next(r['after'] for r in rows if r['operation'] == 'inc_beta'), 'bounded')

    def test_new_label_requires_review(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for file in ('research/mathlib/cases.json', 'research/verification/implementation-coverage.json'):
                dest = root / file
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(ROOT / file, dest)
            p = root / 'research/verification/implementation-coverage.json'
            groups = json.loads(p.read_text())['groups']
            for group in groups:
                for name in group['reviewed_sources']:
                    dest = root / name
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.touch()
            p = root / 'research/mathlib/cases.json'
            d = json.loads(p.read_text())
            d['cases'][0]['operations'].append('unreviewed_fixture')
            p.write_text(json.dumps(d))
            with self.assertRaisesRegex(ValueError, 'unreviewed_fixture'):
                inventory(root)


if __name__ == '__main__':
    unittest.main()
