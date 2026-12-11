"""Inventory regression tests; not a native verification or proof certificate."""
import copy
import unittest
from collections import Counter

import plan


class MasterCampaignTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = plan.catalog(plan.ROOT)
        cls.problems = {p['id']:p for p in plan.load(plan.ROOT,'l4-bank.json')['problems']}
        cls.report = plan.build()

    def test_inventory(self):
        self.assertEqual(self.report['total_work_items'],self.catalog['total_work_items'])
        self.assertEqual(self.report['executable_targets'],len(self.problems))
        self.assertEqual(self.report['operation_labels'],self.report['operation_labels_with_new_or_prior_batch_support']+len(self.report['operation_labels_with_reference_case_only']))
        self.assertEqual(self.report['readiness_counts']['implementation_required'],self.catalog['counts']['implementation_gap'])

    def test_every_bank03_problem_preserved(self):
        self.assertTrue(all(self.problems[p['id']]==p for p in plan.load(plan.ROOT,'l4-bank-03.json')['problems']))

    def test_every_generated_problem_preserved(self):
        for name in ('l4-campaign-jets.json','l4-campaign-structure.json'):
            self.assertTrue(all(self.problems[p['id']]==p for p in plan.load(plan.ROOT,name)['problems']))

    def test_missing_contract(self):
        report=copy.deepcopy(self.report)
        report['work_items'].pop()
        with self.assertRaisesRegex(ValueError,'incomplete contract inventory'):
            plan.validate(report,self.catalog,self.problems)

    def test_unknown_proof(self):
        report=copy.deepcopy(self.report)
        report['work_items'][0]['supporting_problem_ids'].append('missing-proof')
        with self.assertRaisesRegex(ValueError,'unknown supporting proof'):
            plan.validate(report,self.catalog,self.problems)

    def test_no_premature_certification(self):
        report=copy.deepcopy(self.report)
        report['work_items'][0]['status']='certified'
        with self.assertRaisesRegex(ValueError,'not a certification ledger'):
            plan.validate(report,self.catalog,self.problems)

    def test_no_silent_promotion_from_support(self):
        report=copy.deepcopy(self.report)
        row=next(r for r in report['work_items'] if r['readiness']=='native_correspondence_required')
        row['readiness']='proved'
        report['readiness_counts']=dict(Counter(r['readiness'] for r in report['work_items']))
        with self.assertRaisesRegex(ValueError,'unsupported readiness claim'):
            plan.validate(report,self.catalog,self.problems)

    def test_determinism(self):
        self.assertEqual(self.report,plan.build())


if __name__=='__main__':
    unittest.main()
