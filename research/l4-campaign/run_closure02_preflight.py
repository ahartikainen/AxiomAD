"""Validate the closure-02 manifest without changing previous campaign pins."""
import argparse
import json
from pathlib import Path

from run_expansion_preflight import CAMPAIGN, ROOT, check_manifest, digest

PREVIOUS = 'l4-expansion-05-07-closure-01'
CURRENT = 'l4-expansion-05-07-closure-02'
PREVIOUS_PATH = f'research/proof-batches/{PREVIOUS}.json'
PREVIOUS_HASH = '5e001089822374506f6cf6ef53177219c7510087f4cbcaf496d08047005e3006'
NATIVE = 'closure02-native-selection-dot'
REGRESSION = 'closure02-selection-adapters'
BINDINGS = {
    (NATIVE, 'structured-selection/report.json', 'source_sha256'): 'structured_selection.rs',
    (NATIVE, 'structured-selection/report.json', 'proof_sha256'): 'StructuredSelectionProof.lean',
    (NATIVE, 'structured-selection/report.json', 'lock_sha256'): 'structured-selection.lock.json',
    (REGRESSION, 'structured-closure02.json', 'source_sha256'): 'structured_selection.rs',
    (REGRESSION, 'structured-closure02.json', 'adapter_sha256'): 'structured_closure02.rs',
    (REGRESSION, 'structured-closure02.json', 'test_sha256'): 'structured_closure02_tests.rs',
    (REGRESSION, 'structured-closure02.json', 'seeded_sha256'): 'seeded.rs',
    (REGRESSION, 'structured-closure02.json', 'policy_sha256'): 'seed_policy.rs',
    (REGRESSION, 'structured-closure02.json', 'layout_sha256'): 'layout_policy.rs',
}
LOCK_SOURCES = {CAMPAIGN + p for p in (
    'structured_selection.rs', 'StructuredSelectionProof.lean', 'run_structured_selection.py',
    'run_workspace_native.py', 'structured-workspace.lock.json', 'layout-policy.lock.json')}
LOCK_SOURCES |= {'scripts/ResearchAudit.lean', 'scripts/NativeIntegrity.lean'}


def check(manifest: dict, root: Path = ROOT) -> dict:
    if manifest.get('batch_id') != CURRENT:
        raise ValueError('Unexpected closure-02 manifest identity')
    if digest(root, PREVIOUS_PATH) != PREVIOUS_HASH:
        raise ValueError('Previous manifest drift')
    previous = json.loads((root/PREVIOUS_PATH).read_text())
    previous_report = check_manifest(previous, root)
    old, new = previous['problems'], manifest['problems']
    if new[:len(old)] != old or [p['id'] for p in new[len(old):]] != [NATIVE, REGRESSION]:
        raise ValueError('Previous check inventory changed or unexpected new checks')
    found = set()
    for problem in new[len(old):]:
        for gate in problem.get('require_json', []):
            keys = gate['key']
            if not keys or not keys[-1].endswith('_sha256'):
                continue
            pair = (problem['id'], gate['path'], keys[0])
            if pair not in BINDINGS or pair in found or len(keys) != 1 or gate.get('root') != 'scratch':
                raise ValueError('Unexpected or duplicate new hash gate')
            if gate['equals'] != digest(root, CAMPAIGN+BINDINGS[pair]):
                raise ValueError('Stale new manifest hash')
            found.add(pair)
    if found != set(BINDINGS):
        raise ValueError('Missing new hash gate')
    lock = json.loads((root/CAMPAIGN/'structured-selection.lock.json').read_text())
    if set(lock['source_sha256']) != LOCK_SOURCES:
        raise ValueError('Unexpected new lock source inventory')
    for path, expected in lock['source_sha256'].items():
        if digest(root, path) != expected:
            raise ValueError(f'Stale new locked source: {path}')
    return {'status':'passed','certification':'infrastructure_only','whole_library_l4':False,
            'manifest':CURRENT,'previous_checks':len(old),'previous_hash_gates':previous_report['hash_gates'],
            'new_hash_gates':len(found),'new_lock_sources':len(LOCK_SOURCES)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    result = check(json.loads(args.manifest.read_text()))
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('x') as out:
        json.dump(result,out,indent=2,sort_keys=True)
        out.write('\n')
