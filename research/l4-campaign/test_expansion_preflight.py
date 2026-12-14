"""Regression controls for stale manifest and lock-source pins."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from run_expansion_preflight import CAMPAIGN, HASH_BINDINGS, LOCK_SOURCES, ROOT, check_manifest


class PreflightTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        paths = {CAMPAIGN + p for p in HASH_BINDINGS.values()}
        for lock in (*LOCK_SOURCES, 'workspace-policy.lock.json'):
            paths.update(json.loads((ROOT / CAMPAIGN / lock).read_text())['source_sha256'])
        for path in paths:
            out = self.root / path
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, out)
        self.manifest = json.loads((ROOT / 'research/proof-batches/l4-expansion-05-07.json').read_text())

    def layout_gate(self):
        for problem in self.manifest['problems']:
            for gate in problem.get('require_json', []):
                if gate['path'] == 'layout-policy/report.json' and gate['key'] == ['lock_sha256']:
                    return problem, gate
        self.fail('missing layout gate')

    def test_corrected_manifest(self):
        self.assertEqual(check_manifest(self.manifest, self.root)['hash_gates'], 21)

    def test_reject_original_stale_hash(self):
        _, gate = self.layout_gate()
        gate['equals'] = '69ea8602b870c76b3359bf82c57e272e2d3163d28bc23ff9ae4c0642ca0f253e'
        with self.assertRaisesRegex(ValueError, 'Stale manifest hash'):
            check_manifest(self.manifest, self.root)

    def test_reject_missing_gate(self):
        problem, gate = self.layout_gate()
        problem['require_json'].remove(gate)
        with self.assertRaisesRegex(ValueError, 'Missing hash gates'):
            check_manifest(self.manifest, self.root)

    def test_reject_duplicate_gate(self):
        problem, gate = self.layout_gate()
        problem['require_json'].append(copy.deepcopy(gate))
        with self.assertRaisesRegex(ValueError, 'duplicate hash gate'):
            check_manifest(self.manifest, self.root)

    def test_reject_changed_locked_source(self):
        with (self.root / CAMPAIGN / 'LayoutPolicyControls.lean').open('a') as f:
            f.write('\n-- altered control\n')
        with self.assertRaisesRegex(ValueError, 'Stale locked source'):
            check_manifest(self.manifest, self.root)

    def test_workspace_lock_source_drift(self):
        with (self.root / CAMPAIGN / 'WorkspaceNativeProof.lean').open('a') as f:
            f.write('\n-- changed proof\n')
        with self.assertRaisesRegex(ValueError, 'Stale manifest hash|Stale locked source'):
            check_manifest(self.manifest, self.root)

    def test_workspace_native_baseline_drift(self):
        with (self.root / 'research/runtime/rust/src/exact_ssa.rs').open('a') as f:
            f.write('\n// changed baseline\n')
        with self.assertRaisesRegex(ValueError, 'Stale locked source'):
            check_manifest(self.manifest, self.root)


if __name__ == '__main__':
    unittest.main()
