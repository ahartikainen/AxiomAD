"""Inventory and dependency regression checks (not Lean theorem audits)."""
import copy
import unittest
from unittest.mock import patch

import build


class MasterBacklogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.coverage = build.load_coverage(build.ROOT)
        cls.catalog = build.build(report=cls.coverage)

    def test_inventory(self):
        counts = self.catalog['counts']
        c = self.coverage['counts']
        self.assertEqual(counts['operation_contract'], 6*c['operation_labels'])
        self.assertEqual(counts['native_helper_closure'], c['native_helpers'])
        self.assertEqual(counts['caller_file_contract'], c['helper_caller_file_associations'])
        self.assertEqual(counts['maturity_group_gate'], c['maturity_groups'])
        self.assertEqual(counts['implementation_category_gate'], c['implementation_groups'])
        self.assertEqual(counts['conditional_native_contract'], c['conditional_native_obligations'])
        self.assertEqual(counts['implementation_gap'], sum(x['native_inventory_status'] == 'missing_dedicated' for x in self.coverage['operation_labels']))
        self.assertEqual(self.catalog['total_work_items'], sum(counts.values()))
        self.assertEqual(self.catalog, build.build(report=self.coverage))

    def test_missing_operation_contract(self):
        c = copy.deepcopy(self.catalog)
        c['work_items'] = [r for r in c['work_items'] if r['id'] != 'operation:exp:spec']
        c['counts']['operation_contract'] -= 1
        c['total_work_items'] -= 1
        with self.assertRaisesRegex(ValueError, 'incomplete contract inventory'):
            build.validate(c, self.coverage)

    def test_missing_caller(self):
        c = copy.deepcopy(self.catalog)
        i = next(i for i, r in enumerate(c['work_items']) if r['kind'] == 'caller_file_contract')
        c['work_items'].pop(i)
        c['counts']['caller_file_contract'] -= 1
        c['total_work_items'] -= 1
        with self.assertRaisesRegex(ValueError, 'incomplete contract inventory'):
            build.validate(c, self.coverage)

    def test_cycle(self):
        c = copy.deepcopy(self.catalog)
        next(r for r in c['work_items'] if r['id'] == 'shared:scope')['depends_on'] = ['whole-library:l4']
        with self.assertRaisesRegex(ValueError, 'cyclic or unknown prerequisite'):
            build.validate(c, self.coverage)

    def test_orphan(self):
        c = copy.deepcopy(self.catalog)
        next(r for r in c['work_items'] if r['id'] == 'whole-library:l4')['depends_on'].remove('category:basic arithmetic')
        with self.assertRaisesRegex(ValueError, 'orphaned obligations'):
            build.validate(c, self.coverage)

    def test_false_certification(self):
        c = copy.deepcopy(self.catalog)
        c['work_items'][0]['status'] = 'certified'
        with self.assertRaisesRegex(ValueError, 'not a certification ledger'):
            build.validate(c, self.coverage)

    def test_inventory_growth_needs_review(self):
        r = copy.deepcopy(self.coverage)
        r['operation_labels'].append(dict(r['operation_labels'][0], operation='unreviewed-op'))
        with self.assertRaisesRegex(ValueError, 'inventory changed'):
            build.build(report=r)

    def test_all_operation_specs_have_individual_focus(self):
        specs = [r for r in self.catalog['work_items'] if r.get('dimension') == 'spec']
        self.assertEqual(len(specs), len({r['semantic_target'] for r in specs}))
        self.assertTrue(all(r['reference_cases'] and r['reviewed_sources'] for r in specs))


if __name__ == '__main__':
    unittest.main()
