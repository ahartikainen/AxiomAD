import copy
import json
import unittest
import plan_campaign as p


class PlanTests(unittest.TestCase):
    def setUp(self):
        self.rows = json.loads((p.HERE / 'historical-obligations.json').read_text())

    def test_inventory(self):
        result = p.build(self.rows)
        self.assertEqual(result['open_obligations'], 1341)
        self.assertEqual(result['operation_labels'], 169)
        self.assertEqual(len(result['missing_implementations']),25)
        self.assertEqual(result['native_obligations_closed_by_this_plan'],0)
        self.assertFalse(result['whole_library_l4'])
        self.assertEqual(sum(len(x['ids']) for x in result['waves']),1341)
        positions = {x['id']: x['wave'] for x in result['items']}
        self.assertTrue(all(positions[d] < positions[x['id']] for x in self.rows for d in x['depends_on']))

    def test_duplicate(self):
        with self.assertRaisesRegex(ValueError,'duplicate'):
            p.build(self.rows + [self.rows[0]])

    def test_unknown_dependency(self):
        rows = copy.deepcopy(self.rows)
        rows[0]['depends_on'].append('unknown')
        with self.assertRaisesRegex(ValueError,'Unknown dependencies'):
            p.build(rows)

    def test_cycle(self):
        rows = copy.deepcopy(self.rows)
        rows[0]['depends_on'].append('whole-library:l4')
        with self.assertRaisesRegex(ValueError,'Cyclic'):
            p.build(rows)

    def test_removed_obligation(self):
        rows = copy.deepcopy(self.rows)
        removed = rows.pop(0)['id']
        for row in rows:
            row['depends_on'] = [d for d in row['depends_on'] if d != removed]
        with self.assertRaisesRegex(ValueError,'disappeared'):
            p.build(self.rows,rows)

    def test_new_obligation_stays_open(self):
        rows = copy.deepcopy(self.rows)
        new = {**rows[0], 'id':'new:extra', 'depends_on':[]}
        rows.append(new)
        result=p.build(self.rows,rows)
        self.assertEqual(result['new_obligations'],['new:extra'])
        self.assertIn('new:extra',result['outside_whole_library_dependency_root'])
        self.assertEqual(result['open_obligations'],1342)
        self.assertFalse(result['whole_library_l4'])

    def test_fake_promotion(self):
        rows = copy.deepcopy(self.rows)
        rows[0]['status']='passed'
        with self.assertRaisesRegex(ValueError,'promotion'):
            p.build(self.rows,rows)

    def test_live_contract_changes_reported(self):
        rows = copy.deepcopy(self.rows)
        rows[0]['contract'] += ' Additional scope.'
        result = p.build(self.rows,rows)
        self.assertIn(rows[0]['id'],result['changed_contracts'])
        self.assertTrue(result['live_inventory_checked'])


if __name__ == '__main__':
    unittest.main()
