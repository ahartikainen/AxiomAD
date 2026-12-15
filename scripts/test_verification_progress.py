"""Inventory and non-promotion regressions for the generated progress atlas."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
import xml.etree.ElementTree as ET

import update_verification_progress as progress


class ProgressTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = progress.ROOT
        cls.data = progress.build(cls.root)
        cls.views = {v['id']: v['items'] for v in cls.data['views']}
        cls.ledger = progress.load(cls.root, progress.LEDGER)

    def test_inventory_and_levels(self):
        c = self.data['counts']
        original = progress.load(self.root, progress.HISTORICAL)
        self.assertTrue({r['id'] for r in original} <= {r['id'] for r in self.views['scope']})
        self.assertEqual(len(self.views['scope']), c['obligations'])
        self.assertEqual(len(self.views['operations']), c['operation_labels'])
        self.assertEqual(len(self.views['helpers']), c['native_helpers'])
        self.assertEqual(len(self.views['cases']), c['research_cases'])
        self.assertEqual(len(self.views['facade']), c['facade_operations'])
        self.assertFalse(self.data['whole_library_l4'])
        self.assertEqual(self.data['whole_group_l4'], 0)
        m = progress.load(self.root, progress.BASE+'maturity.json')['operations']
        actual = {name for row in m for name in row.get('native_l4', {}).get('verified_scoped_paths', {})}
        self.assertEqual(actual, {r['id'] for r in self.views['maturity'] if r['level']==4})
        self.assertEqual(len(actual), c['scoped_l4_paths'])
        for name, rows in self.views.items():
            if name != 'maturity':
                self.assertTrue(all(r['level'] is None for r in rows))

    def test_incomplete_receipts_fail(self):
        e = deepcopy(self.ledger['runs'][-1])
        e['summary']['counts']['failed'] = 1
        with self.assertRaisesRegex(ValueError, 'full-manifest'):
            progress.validate_receipt(self.root, e, self.ledger['repository'])
        e = deepcopy(self.ledger['runs'][-1]); e['summary']['missing_shards'] = [0]
        with self.assertRaisesRegex(ValueError, 'pass completely'):
            progress.validate_receipt(self.root, e, self.ledger['repository'])
        e = deepcopy(self.ledger['runs'][-1]); e['manifest_sha256'] = '0'*64
        with self.assertRaisesRegex(ValueError, 'manifest changed'):
            progress.validate_receipt(self.root, e, self.ledger['repository'])

    def test_run_summary_parser(self):
        s = self.ledger['runs'][-1]['summary']
        log = '\n'.join('combine\tCollect\t2026-12-15T05:20:31.7226019Z '+line for line in json.dumps(s, indent=2).splitlines())
        self.assertEqual(progress.parse_summary(log), s)
        with self.assertRaises(ValueError):
            progress.parse_summary(log+'\n'+log)
        with self.assertRaises(ValueError):
            progress.parse_summary('not a complete summary')

    def test_repeat_and_pending(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            batch = root / progress.BATCH; batch.mkdir(parents=True)
            ledger = {'schema_version':1, 'repository':self.ledger['repository'], 'runs':[]}
            original = deepcopy(self.ledger['runs'][-1]); source = progress.raw(self.root, original['manifest'])
            path = root / original['manifest']; path.write_bytes(source)
            ledger['runs'].append(original)
            repeated = deepcopy(original); repeated['summary']['run_id'] += 1
            ledger['runs'].append(repeated)
            next_manifest = json.loads(source); next_manifest['batch_id'] = 'next-test'
            next_manifest['problems'].append({'id':'new-target','kind':'lean','theorems':['T']})
            new = batch/'next-test.json'; new.write_text(json.dumps(next_manifest))
            (batch/'current.txt').write_text(new.relative_to(root).as_posix()+'\n')
            rows, runs, _ = progress.campaign_rows(root, ledger)
            self.assertEqual(runs[-1]['new_targets'], 0)
            self.assertEqual(sum(r['status']=='Historical batch pass' for r in rows), len(json.loads(source)['problems']))
            self.assertEqual([r['id'] for r in rows if r['status']=='Awaiting reviewed run'], ['new-target'])
            self.assertTrue(all(r['level'] is None for r in rows))

    def test_outputs(self):
        s = progress.make_svg(self.data)
        root = ET.fromstring(s)
        circles = root.findall('.//{http://www.w3.org/2000/svg}circle')
        # Seven level legend dots, unknown and supporting evidence.
        self.assertEqual(len(circles)-9, sum(len(v) for v in self.views.values()))
        self.assertEqual(s, progress.make_svg(self.data))
        section = progress.readme_section(self.data)
        readme = (self.root/'README.md').read_text(encoding='utf-8')
        self.assertEqual(progress.update_readme(readme, section), readme)
        html = progress.make_html(self.root, self.data)
        self.assertNotIn('__AXIOMAD_PROGRESS_DATA__', html)
        self.assertEqual(html, (self.root/progress.HTML).read_text(encoding='utf-8'))


if __name__ == '__main__':
    unittest.main()
