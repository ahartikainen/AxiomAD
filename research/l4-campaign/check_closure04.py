"""Fail closed on stale closure-04 source pins or changed reused proof."""
import argparse
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CAMPAIGN = ROOT/'research/l4-campaign'
MANIFESTS = ROOT/'research/proof-batches'
BATCH = 'l4-expansion-05-07-closure-04'
PREVIOUS = MANIFESTS/'l4-expansion-05-07-closure-03.json'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(path):
    manifest = json.loads(path.read_text())
    if manifest['batch_id'] != BATCH:
        raise ValueError('incorrect closure 04 manifest')
    problems = {p['id']: p for p in manifest['problems']}
    if len(problems) != len(manifest['problems']) or set(problems) != {
        'closure03-normalized-order', 'closure04-key-reference', 'closure04-key-bridge',
        'closure04-native-grid', 'closure04-adapter-regressions'}:
        raise ValueError('unexpected closure 04 inventory')
    old = copy.deepcopy(next(p for p in json.loads(PREVIOUS.read_text())['problems']
                             if p['id'] == 'closure03-normalized-order'))
    old['depends_on'] = []
    old['group'] = '207-l4-key-bridge'
    if problems[old['id']] != old:
        raise ValueError('previous normalized-order proof changed')
    ref = problems['closure04-key-reference']
    if ref['candidates'] != [{'id':'exact','tactics':'cases maximum <;> decide'}]:
        raise ValueError('shared key reference proof mismatch')
    if set(problems['closure04-key-bridge']['depends_on']) != {old['id'],ref['id']}:
        raise ValueError('incorrect key bridge imports')
    lock_path = CAMPAIGN/'matrix-grid.lock.json'
    lock = json.loads(lock_path.read_text())
    for name,expected in lock['source_sha256'].items():
        if digest(ROOT/name) != expected:
            raise ValueError(f'stale lock source: {name}')
    bindings = {
        'closure04-native-grid': {
            'source_sha256': CAMPAIGN/'structured_matrix_grid.rs',
            'proof_sha256': CAMPAIGN/'StructuredMatrixGridProof.lean',
            'composition_sha256': CAMPAIGN/'MatrixBlockComposition.lean',
            'key_reference_sha256': ROOT/ref['template'],
            'lock_sha256': lock_path,
            'selection_lock_sha256': CAMPAIGN/'structured-selection.lock.json',
        },
        'closure04-adapter-regressions': {
            'source_sha256': CAMPAIGN/'structured_matrix_grid.rs',
            'adapter_sha256': CAMPAIGN/'structured_closure04.rs',
            'test_sha256': CAMPAIGN/'structured_closure04_tests.rs',
            'seeded_sha256': CAMPAIGN/'seeded.rs',
            'policy_sha256': CAMPAIGN/'seed_policy.rs',
            'layout_sha256': CAMPAIGN/'layout_policy.rs',
        },
    }
    for pid,paths in bindings.items():
        gates = problems[pid]['require_json']
        for field,source in paths.items():
            found = [g for g in gates if g['key'] == [field]]
            if len(found) != 1 or found[0]['equals'] != digest(source):
                raise ValueError(f'stale or missing manifest gate: {pid}:{field}')
    print('closure 04 source and reference pins passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest',type=Path,required=True)
    check(parser.parse_args().manifest)
