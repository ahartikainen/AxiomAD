"""Controls for source/adapter and locked native evidence pins."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from run_expansion_preflight import (CAMPAIGN, HASH_BINDINGS, LOCK_SOURCES,
                                     NEXT_BINDINGS, NEXT_VERSION, ROOT, check_manifest)


class StructuredPreflightTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        paths = {CAMPAIGN+p for p in (*HASH_BINDINGS.values(),*NEXT_BINDINGS.values())}
        for name in (*LOCK_SOURCES,'workspace-policy.lock.json','structured-workspace.lock.json'):
            paths.update(json.loads((ROOT/CAMPAIGN/name).read_text())['source_sha256'])
        for path in paths:
            dest = self.root/path
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/path,dest)
        self.manifest = json.loads((ROOT/f'research/proof-batches/{NEXT_VERSION}.json').read_text())

    def gate(self,path,key):
        for problem in self.manifest['problems']:
            for gate in problem.get('require_json',[]):
                if gate['path'] == path and gate['key'] == [key]:
                    return problem,gate
        self.fail('missing gate')

    def test_all_pins(self):
        report = check_manifest(self.manifest,self.root)
        self.assertEqual(report['hash_gates'],len(HASH_BINDINGS)+len(NEXT_BINDINGS))
        self.assertEqual(report['lock_sources']['structured-workspace.lock.json'],8)

    def test_stale_lock(self):
        _,gate = self.gate('structured-workspace/report.json','lock_sha256')
        gate['equals'] = '0'*64
        with self.assertRaisesRegex(ValueError,'Stale manifest hash'):
            check_manifest(self.manifest,self.root)

    def test_missing_adapter(self):
        problem,gate = self.gate('structured-next.json','adapter_sha256')
        problem['require_json'].remove(gate)
        with self.assertRaisesRegex(ValueError,'Missing hash gates'):
            check_manifest(self.manifest,self.root)

    def test_duplicate_source(self):
        problem,gate = self.gate('structured-next.json','source_sha256')
        problem['require_json'].append(copy.deepcopy(gate))
        with self.assertRaisesRegex(ValueError,'duplicate hash gate'):
            check_manifest(self.manifest,self.root)

    def test_runner_drift(self):
        with (self.root/CAMPAIGN/'run_structured_workspace.py').open('a') as f:
            f.write('\n# modified\n')
        with self.assertRaisesRegex(ValueError,'Stale locked source'):
            check_manifest(self.manifest,self.root)

    def test_adapter_drift(self):
        with (self.root/CAMPAIGN/'structured_next.rs').open('a') as f:
            f.write('\n// modified\n')
        with self.assertRaisesRegex(ValueError,'Stale manifest hash'):
            check_manifest(self.manifest,self.root)


if __name__ == '__main__':
    unittest.main()
