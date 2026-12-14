"""Fail closed if an expansion manifest pins stale source or lock hashes."""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CAMPAIGN = 'research/l4-campaign/'

# Each report hash is tied to its source, not just to any matching hex string.
HASH_BINDINGS = {
    ('l4-expansion-native.json', 'policy_sha256'): 'seed_policy.rs',
    ('l4-expansion-native.json', 'layout_sha256'): 'layout_policy.rs',
    ('l4-expansion-native.json', 'source_sha256'): 'seeded.rs',
    ('seed-policy/report.json', 'policy_sha256'): 'seed_policy.rs',
    ('seed-policy/report.json', 'lock_sha256'): 'seed-policy.lock.json',
    ('layout-reference.json', 'source_sha256'): 'LayoutSchedule.lean',
    ('layout-policy/report.json', 'policy_sha256'): 'layout_policy.rs',
    ('layout-policy/report.json', 'lock_sha256'): 'layout-policy.lock.json',
    ('expansion-loops.json', 'source_sha256'): 'ExpansionLoops.lean',
    ('expansion-regressions.json', 'source_sha256'): 'seeded.rs',
    ('expansion-regressions.json', 'policy_sha256'): 'seed_policy.rs',
    ('expansion-regressions.json', 'layout_sha256'): 'layout_policy.rs',
    ('expansion-regressions.json', 'test_sha256'): 'expansion04_tests.rs',
    ('workspace-policy/report.json', 'source_sha256'): 'seeded.rs',
    ('workspace-policy/report.json', 'proof_sha256'): 'WorkspaceNativeProof.lean',
    ('workspace-policy/report.json', 'lock_sha256'): 'workspace-policy.lock.json',
    ('structured-ad-lifetime.json', 'source_sha256'): 'StructuredADLifetime.lean',
    ('expansion57-regressions.json', 'source_sha256'): 'seeded.rs',
    ('expansion57-regressions.json', 'policy_sha256'): 'seed_policy.rs',
    ('expansion57-regressions.json', 'layout_sha256'): 'layout_policy.rs',
    ('expansion57-regressions.json', 'test_sha256'): 'expansion57_tests.rs',
}
NEXT_VERSION = 'l4-expansion-05-07-closure-01'
NEXT_BINDINGS = {
    ('structured-workspace/report.json', 'source_sha256'): 'structured_workspace.rs',
    ('structured-workspace/report.json', 'proof_sha256'): 'StructuredWorkspaceProof.lean',
    ('structured-workspace/report.json', 'lock_sha256'): 'structured-workspace.lock.json',
    ('structured-next.json', 'source_sha256'): 'structured_workspace.rs',
    ('structured-next.json', 'adapter_sha256'): 'structured_next.rs',
    ('structured-next.json', 'test_sha256'): 'structured_next_tests.rs',
    ('structured-next.json', 'seeded_sha256'): 'seeded.rs',
    ('structured-next.json', 'policy_sha256'): 'seed_policy.rs',
    ('structured-next.json', 'layout_sha256'): 'layout_policy.rs',
}
REQUIRED_03 = set(list(HASH_BINDINGS)[:8])
REQUIRED_04 = set(list(HASH_BINDINGS)[:13])
LOCK_SOURCES = {
    'seed-policy.lock.json': {'SeedPolicyControls.lean', 'SeedPolicyProof.lean',
                              'seed_policy.rs', 'run_seed_policy.py'},
    'layout-policy.lock.json': {'LayoutPolicyControls.lean', 'LayoutPolicyProof.lean',
                                'layout_policy.rs', 'run_layout_policy.py'},
}


def digest(root: Path, relative: str) -> str:
    path = (root / relative).resolve()
    if not path.is_relative_to(root.resolve()) or not path.is_file():
        raise ValueError(f'Invalid or missing pinned source: {relative}')
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest(manifest: dict, root: Path = ROOT) -> dict:
    version = manifest['batch_id']
    if version not in ('l4-expansion-03', 'l4-expansion-04', 'l4-expansion-05-07', NEXT_VERSION):
        raise ValueError(f'Unsupported preflight manifest: {version}')
    required = (REQUIRED_03 if version.endswith('03') else REQUIRED_04 if version.endswith('04')
                else set(HASH_BINDINGS))
    bindings = dict(HASH_BINDINGS)
    if version == NEXT_VERSION:
        bindings.update(NEXT_BINDINGS)
        required |= set(NEXT_BINDINGS)
    found = {}
    for problem in manifest['problems']:
        for gate in problem.get('require_json', []):
            keys = gate['key']
            if not keys or not keys[-1].endswith('_sha256'):
                continue
            pair = (gate['path'], keys[0])
            if len(keys) != 1 or gate.get('root') != 'scratch' or pair not in required or pair in found:
                raise ValueError(f'Unknown or duplicate hash gate: {gate}')
            expected = digest(root, CAMPAIGN + bindings[pair])
            if gate['equals'] != expected:
                raise ValueError(f'Stale manifest hash for {pair}: {gate["equals"]} != {expected}')
            found[pair] = expected
    if set(found) != required:
        raise ValueError(f'Missing hash gates: {sorted(required-set(found))}')
    locked = {}
    for name, sources in LOCK_SOURCES.items():
        entries = json.loads((root / CAMPAIGN / name).read_text())['source_sha256']
        required_sources = {CAMPAIGN + p for p in sources} | {'scripts/NativeIntegrity.lean', 'scripts/ResearchAudit.lean'}
        if set(entries) != required_sources:
            raise ValueError(f'Unexpected lock source inventory: {name}')
        for path, expected in entries.items():
            if digest(root, path) != expected:
                raise ValueError(f'Stale locked source: {name}: {path}')
        locked[name] = len(entries)
    if version in ('l4-expansion-05-07', NEXT_VERSION):
        name = 'workspace-policy.lock.json'
        entries = json.loads((root / CAMPAIGN / name).read_text())['source_sha256']
        native = json.loads((root / CAMPAIGN / 'source-baseline.json').read_text())['files']
        required_sources = {CAMPAIGN + p for p in
            ('seeded.rs', 'seed_policy.rs', 'source-baseline.json', 'WorkspaceNativeProof.lean',
             'ExpansionLoops.lean', 'run_workspace_native.py')}
        required_sources |= {'research/runtime/rust/src/' + p for p in native}
        required_sources |= {'scripts/NativeIntegrity.lean', 'scripts/ResearchAudit.lean'}
        if set(entries) != required_sources:
            raise ValueError(f'Unexpected lock source inventory: {name}')
        for path, expected in entries.items():
            if digest(root, path) != expected:
                raise ValueError(f'Stale locked source: {name}: {path}')
        locked[name] = len(entries)
    if version == NEXT_VERSION:
        name = 'structured-workspace.lock.json'
        entries = json.loads((root / CAMPAIGN / name).read_text())['source_sha256']
        required_sources = {CAMPAIGN + p for p in
            ('structured_workspace.rs', 'StructuredWorkspaceProof.lean', 'ExpansionLoops.lean',
             'run_structured_workspace.py', 'run_workspace_native.py', 'workspace-policy.lock.json')}
        required_sources |= {'scripts/NativeIntegrity.lean', 'scripts/ResearchAudit.lean'}
        if set(entries) != required_sources:
            raise ValueError(f'Unexpected lock source inventory: {name}')
        for path, expected in entries.items():
            if digest(root, path) != expected:
                raise ValueError(f'Stale locked source: {name}: {path}')
        locked[name] = len(entries)
    return {'status': 'passed', 'certification': 'infrastructure_only', 'whole_library_l4': False,
            'manifest': version, 'hash_gates': len(found), 'lock_sources': locked}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = check_manifest(json.loads(args.manifest.read_text()))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('x') as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
