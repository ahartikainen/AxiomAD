"""Fail-closed controls for the new native and regression report pins."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from run_closure02_preflight import BINDINGS, CAMPAIGN, CURRENT, LOCK_SOURCES, PREVIOUS_PATH, ROOT, check
from run_expansion_preflight import HASH_BINDINGS, NEXT_BINDINGS, LOCK_SOURCES as OLD_LOCKS


class Closure02PreflightTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        paths = {PREVIOUS_PATH} | LOCK_SOURCES | {CAMPAIGN+p for p in BINDINGS.values()}
        paths |= {CAMPAIGN+p for p in (*HASH_BINDINGS.values(),*NEXT_BINDINGS.values())}
        for name in (*OLD_LOCKS,'workspace-policy.lock.json','structured-workspace.lock.json'):
            paths.update(json.loads((ROOT/CAMPAIGN/name).read_text())['source_sha256'])
        for path in paths:
            dest = self.root/path
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/path,dest)
        self.manifest = json.loads((ROOT/f'research/proof-batches/{CURRENT}.json').read_text())

    def gate(self):
        for problem in self.manifest['problems'][-2:]:
            for gate in problem['require_json']:
                if gate['key'] == ['lock_sha256']:
                    return problem,gate
        self.fail('missing native lock gate')

    def test_pins(self):
        result = check(self.manifest,self.root)
        self.assertEqual((result['previous_checks'],result['previous_hash_gates'],result['new_hash_gates']), (14,30,9))

    def test_stale_gate(self):
        _,gate = self.gate()
        gate['equals'] = '0'*64
        with self.assertRaisesRegex(ValueError,'Stale new manifest hash'):
            check(self.manifest,self.root)

    def test_missing_gate(self):
        problem,gate = self.gate()
        problem['require_json'].remove(gate)
        with self.assertRaisesRegex(ValueError,'Missing new hash gate'):
            check(self.manifest,self.root)

    def test_duplicate_gate(self):
        problem,gate = self.gate()
        problem['require_json'].append(copy.deepcopy(gate))
        with self.assertRaisesRegex(ValueError,'duplicate new hash gate'):
            check(self.manifest,self.root)

    def test_previous_inventory(self):
        self.manifest['problems'][0]['timeout_seconds'] += 1
        with self.assertRaisesRegex(ValueError,'Previous check inventory changed'):
            check(self.manifest,self.root)

    def test_runner_drift(self):
        with (self.root/CAMPAIGN/'run_structured_selection.py').open('a') as f:
            f.write('\n# modified\n')
        with self.assertRaisesRegex(ValueError,'Stale new locked source'):
            check(self.manifest,self.root)

    def test_previous_manifest_drift(self):
        with (self.root/PREVIOUS_PATH).open('a') as f:
            f.write('\n')
        with self.assertRaisesRegex(ValueError,'Previous manifest drift'):
            check(self.manifest,self.root)


if __name__ == '__main__':
    unittest.main()
