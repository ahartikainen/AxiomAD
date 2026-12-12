#!/usr/bin/env python3
"""Regression checks: historical support never promotes scope closure."""
import copy
import unittest
import review


class ReviewTests(unittest.TestCase):
    def setUp(self):
        self.known = {'p': {}, 'q': {}}
        self.mapping = dict(certification='planning_only', integrity_status='passed', total_work_items=2,
                            work_items=[dict(id='a', kind='shared_contract', status='scope_closure_open',
                                             evidence_scope='support_only_not_closure', supporting_problem_ids=['p'],
                                             depends_on=[], readiness='shared_contract_required', contract='a',
                                             reviewed_sources=[]),
                                        dict(id='b', kind='operation_contract', status='scope_closure_open',
                                             evidence_scope='support_only_not_closure', supporting_problem_ids=['p'],
                                             depends_on=['a'], readiness='native_correspondence_required', contract='b',
                                             reviewed_sources=[])])

    def test_support_is_not_closure(self):
        report = review.map_support(self.mapping, self.known)
        self.assertEqual(report['items_with_historical_support'], 2)
        self.assertEqual(report['distinct_linked_historical_targets'], 1)
        self.assertEqual(report['unlinked_historical_targets'], ['q'])
        self.assertEqual(report['shared_contracts'][0]['direct_dependents'], 1)
        self.assertTrue(all(x['status'] == 'scope_closure_open' for x in report['scope_items']))

    def test_unknown_proof(self):
        mapping = copy.deepcopy(self.mapping)
        mapping['work_items'][0]['supporting_problem_ids'] = ['unknown']
        with self.assertRaisesRegex(ValueError, 'unrecognized'):
            review.map_support(mapping, self.known)

    def test_no_promotion(self):
        mapping = copy.deepcopy(self.mapping)
        mapping['work_items'][0]['status'] = 'certified'
        with self.assertRaisesRegex(ValueError, 'certification promotion'):
            review.map_support(mapping, self.known)

    def test_historical_ledger(self):
        known, receipt = review.historical_ledger()
        self.assertEqual(len(known), receipt['counts']['total_lean'])
        self.assertEqual(receipt['counts']['new_lean'], 14)


if __name__ == '__main__':
    unittest.main()
