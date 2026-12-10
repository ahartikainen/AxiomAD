#!/usr/bin/env python3
"""Exercise the complete live registry and negative coverage gates."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check


class CoverageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = check.build()

    def test_all_registries_and_locks(self):
        r = self.report
        for key in ('maturity_groups', 'implementation_groups', 'operation_labels', 'native_helpers'):
            self.assertEqual(len(r[key]), r['counts'][key])
        self.assertEqual(r['counts']['scoped_l4_paths'], sum(len(g['verified_scoped_paths']) for g in r['maturity_groups']))
        self.assertFalse(r['whole_library_l4'])
        self.assertFalse(r['fresh_kernel_replay'])
        self.assertTrue(all(g['required_contracts'] for g in r['maturity_groups']))
        self.assertTrue(all(x['status'] == 'whole_operation_open' for x in r['operation_labels']))

    def mutated_registry(self, filename, mutate, regex):
        original = check.read
        def read(root, name):
            value = original(root, name)
            if name == filename:
                mutate(value)
            return value
        with patch.object(check, 'read', side_effect=read):
            with self.assertRaisesRegex((ValueError, KeyError), regex):
                check.build()

    def test_unreviewed_maturity_group(self):
        def add(d):
            d['operations'].append(dict(d['operations'][0], operation='new-operation'))
        self.mutated_registry(check.BASE + 'maturity.json', add, 'maturity groups requires scope review')

    def test_missing_implementation_label(self):
        self.mutated_registry(check.BASE + 'implementation-coverage.json',
                              lambda d: d['groups'][0]['operations'].pop(), 'labels requires scope review')

    def test_false_whole_group_promotion(self):
        self.mutated_registry(check.BASE + 'maturity.json',
                              lambda d: d['operations'][0]['native_l4'].update(complete=True),
                              'whole-group promotion')

    def test_missing_locked_theorem(self):
        def replace(d):
            d['operations'][0]['native_l4']['verified_scoped_paths']['exact_scalar_negation_words']['theorems'] = ['fake']
        self.mutated_registry(check.BASE + 'maturity.json', replace, 'theorem binding')

    def test_native_digest_tampering(self):
        def corrupt(d):
            next(iter(d['contracts'].values()))['sha256'] = '0'*64
        self.mutated_registry(check.BASE + 'native-contracts.lock.json', corrupt, 'native closure digest')

    def test_stale_source_hash(self):
        def corrupt(d):
            name = next(iter(d['source_sha256']))
            d['source_sha256'][name] = '0'*64
        self.mutated_registry(check.BASE + 'exact-negation/contracts.lock.json', corrupt, 'stale lock source')

    def test_unreviewed_helper_caller(self):
        self.mutated_registry(check.SPEC, lambda d: d['native_helpers'][0]['callers'].clear(), 'callers requires scope review')

    def test_duplicate_json_and_unsafe_path(self):
        with self.assertRaisesRegex(ValueError, 'duplicate JSON key'):
            json.loads('{"a":1,"a":2}', object_pairs_hook=check.unique_object)
        with self.assertRaisesRegex(ValueError, 'path escapes'):
            check.regular(check.ROOT, '../escape')


if __name__ == '__main__':
    unittest.main()
