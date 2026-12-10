#!/usr/bin/env python3
"""Read-only L4 coverage/integrity census. Never substitutes for a kernel replay.

Default mode checks the completeness of the reviewed inventory and validates
existing lock bindings; open mathematical obligations are reported, not passed
as native refinements. --require-complete is intentionally fail-closed until
reviewed whole-group certification contracts are integrated.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import shlex
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import native_integrity as native
from build_implementation_inventory import inventory

BASE = 'research/verification/'
SPEC = 'research/proof-batches/l4-coverage/required.json'
HEX = re.compile(r'[0-9a-f]{64}\Z')


def read(root, name):
    return json.loads(regular(root, name).read_text(encoding='utf-8'), object_pairs_hook=unique_object)


def unique_object(items):
    d = {}
    for key, value in items:
        if key in d:
            raise ValueError(f'duplicate JSON key: {key}')
        d[key] = value
    return d


def regular(root, name):
    p = Path(name)
    if p.is_absolute() or '..' in p.parts:
        raise ValueError(f'path escapes repository: {name}')
    q = root / p
    if not q.is_file() or q.is_symlink() or not q.resolve().is_relative_to(root.resolve()):
        raise ValueError(f'missing or unsafe evidence file: {name}')
    return q


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def index(rows, field):
    out = {}
    for row in rows:
        key = row[field]
        if not isinstance(key, str) or not key or key in out:
            raise ValueError(f'invalid or duplicate {field}: {key}')
        out[key] = row
    return out


def same_keys(label, expected, actual):
    if set(expected) != set(actual):
        raise ValueError(f'{label} requires scope review: missing={sorted(set(expected)-set(actual))}; new={sorted(set(actual)-set(expected))}')


def locks(root):
    result = {}
    checks = 0
    for p in sorted((root / BASE).rglob('*contracts.lock.json')):
        name = p.relative_to(root).as_posix()
        lock = read(root, name)
        if lock.get('schema_version') != 1 or not lock.get('contracts'):
            raise ValueError(f'unsupported or empty contract lock: {name}')
        for theorem, fingerprint in lock['contracts'].items():
            if name == BASE + 'native-contracts.lock.json':
                local = fingerprint['local_dependencies']
                external = fingerprint['external_dependencies']
                if theorem not in local or not all(isinstance(v, str) and HEX.fullmatch(v) for v in local.values()):
                    raise ValueError(f'invalid native dependency fingerprints: {theorem}')
                if external != sorted(set(external)) or fingerprint['sha256'] != native.sha(native.canonical({'local': local, 'external': external})):
                    raise ValueError(f'invalid native closure digest: {theorem}')
            elif not isinstance(fingerprint, str) or not HEX.fullmatch(fingerprint):
                raise ValueError(f'invalid fingerprint: {name}:{theorem}')
        if 'source_sha256' in lock:
            if not lock['source_sha256']:
                raise ValueError(f'empty source binding: {name}')
            for source, expected in lock['source_sha256'].items():
                checks += 1
                if sha(regular(root, source)) != expected:
                    raise ValueError(f'stale lock source: {name}: {source}')
        elif name == BASE + 'exact-arithmetic/policy-contracts.lock.json':
            checks += 1
            if sha(regular(root, BASE + 'exact-arithmetic/contracts.lock.json')) != lock['round91_lock_sha256']:
                raise ValueError('exact arithmetic policy dependency lock mismatch')
        elif name != BASE + 'native-contracts.lock.json':
            raise ValueError(f'unknown source binding format: {name}')
        result[name] = lock
    return result, checks


def scoped_path(root, claim, lock_data):
    if claim.get('level') != 4 or claim.get('complete') is not True:
        raise ValueError('invalid scoped L4 declaration')
    for key in ('scope', 'excluded', 'trusted_boundary', 'rust_source', 'proof_lock', 'audit'):
        if not claim.get(key):
            raise ValueError(f'incomplete scoped L4 claim: {key}')
    source = claim['rust_source']
    regular(root, source)
    lock = lock_data[claim['proof_lock']]
    names = claim['theorems']
    if not names or len(names) != len(set(names)) or not set(names) <= set(lock['contracts']):
        raise ValueError('missing or duplicate scoped L4 theorem binding')
    dep = claim.get('dependency_proof_lock')
    if dep is not None and dep not in lock_data:
        raise ValueError('missing dependency lock')
    sources = set(lock.get('source_sha256', {}))
    if dep:
        sources.update(lock_data[dep].get('source_sha256', {}))
    if source not in sources:
        raise ValueError(f'scoped L4 Rust source not bound to a lock: {source}')
    argv = shlex.split(claim['audit']) + claim.get('audit_arguments', [])
    regular(root, argv[0])
    if not argv[0].startswith('scripts/') or any(not isinstance(a,str) or not a.startswith('--') for a in argv[1:]):
        raise ValueError('invalid scoped audit entry point')
    return {'status': 'locked_scope_integrity_passed', 'theorems': names, 'proof_lock': claim['proof_lock'],
            'proof_lock_sha256': sha(regular(root, claim['proof_lock'])), 'rust_source': source,
            'scope': claim['scope'], 'excluded': claim['excluded'], 'audit': argv,
            'fresh_kernel_replay': False}


def build(root=ROOT):
    root = Path(root).resolve()
    spec = read(root, SPEC)
    if spec.get('schema_version') != 1:
        raise ValueError('unsupported coverage schema')
    maturity = index(read(root, BASE + 'maturity.json')['operations'], 'operation')
    reviewed = index(spec['maturity_groups'], 'operation')
    same_keys('maturity groups', reviewed, maturity)
    coverage = index(read(root, BASE + 'implementation-coverage.json')['groups'], 'group')
    reviewed_categories = index(spec['implementation_groups'], 'group')
    same_keys('implementation groups', reviewed_categories, coverage)
    rows, _ = inventory(root)
    cases = index(read(root, 'research/mathlib/cases.json')['cases'], 'id')
    for key, group in coverage.items():
        expected = reviewed_categories[key]
        same_keys(f'{key}: labels', expected['operations'], group['operations'])
        same_keys(f'{key}: sources', expected['reviewed_sources'], group['reviewed_sources'])
        if not group.get('remaining') or not expected.get('required_contracts'):
            raise ValueError(f'empty required scope: {key}')
    # The reviewed requirements are explicit inventory, not inferred proofs.
    lock_data, checks = locks(root)
    native_registry = native.load_registry(root / BASE / 'native-registry.json')
    native.check_caller_inventory(native_registry, root)
    native.check_scope(read(root, BASE + 'native-scope.lock.json')['files'], native.source_scope(root))
    native_lock = lock_data[BASE + 'native-contracts.lock.json']
    if native.algorithm_bindings(native_registry) != native_lock['algorithms']:
        raise ValueError('native helper binding changed')
    helpers = index(native_registry['algorithms'], 'id')
    expected_helpers = index(spec['native_helpers'], 'id')
    same_keys('native helpers', expected_helpers, helpers)
    helper_rows = []
    for key, a in helpers.items():
        old = expected_helpers[key]
        for field in ('source', 'rust_symbol', 'generated_symbol', 'theorem'):
            if a[field] != old[field]:
                raise ValueError(f'native helper binding requires review: {key}:{field}')
        same_keys(f'{key}: callers', old['callers'], a['callers'])
        if a['theorem'] not in native_lock['contracts']:
            raise ValueError(f'native helper theorem not locked: {key}')
        regular(root, a['source'])
        for caller in a['callers']:
            regular(root, caller)
        helper_rows.append({'id': key, 'status': 'caller_refinement_open', 'theorem': a['theorem'],
                            'source': a['source'], 'generated_symbol': a['generated_symbol'],
                            'callers': [{'source': p, 'status': 'open', 'required': 'prove actual call-site preconditions, result and error propagation against extracted semantics'} for p in a['callers']],
                            'no_external_caller_inventory': not a['callers']})
    conditional = index(native_registry['conditional'], 'id')
    same_keys('conditional obligations', spec['conditional_ids'], conditional)
    group_rows, scoped_ids = [], set()
    for key, row in maturity.items():
        requirement = reviewed[key]
        if not requirement['required_contracts'] or not row.get('remaining'):
            raise ValueError(f'empty operation requirement: {key}')
        if not row['research_cases'] or not set(row['research_cases']) <= cases.keys():
            raise ValueError(f'unknown reference case for {key}')
        if row.get('verified_reference_level', -1) not in range(4):
            raise ValueError(f'unsupported reference maturity claim: {key}')
        paths = row.get('native_l4', {}).get('verified_scoped_paths', {})
        audited = []
        for path, claim in paths.items():
            if path in scoped_ids:
                raise ValueError(f'duplicate scoped L4 path: {path}')
            scoped_ids.add(path)
            audited.append({'id': path, **scoped_path(root, claim, lock_data)})
        # Never interpret a registry boolean or an exploratory batch as an
        # independently audited whole-group proof. Future certification must
        # extend this gate with reviewed full-scope contract bindings.
        if row.get('native_l4', {}).get('complete') is True:
            raise ValueError(f'{key}: whole-group promotion requires a reviewed certification gate, not a registry flag')
        group_rows.append({'operation': key, 'status': 'whole_group_open', 'reference_level': row['verified_reference_level'],
                           'reference_cases': row['research_cases'], 'remaining': row['remaining'],
                           'required_contracts': requirement['required_contracts'],
                           'verified_scoped_paths': audited})
    # Coverage labels can go beyond the 39 maturity groups. No implicit
    # equivalence between e.g. a scalar operation and every Stan overload.
    categories = [{'group': g['group'], 'status': 'whole_group_open', 'labels': g['operations'],
                   'native_scope': g['scope'], 'remaining': g['remaining'], 'reviewed_sources': g['reviewed_sources'],
                   'required_contracts': reviewed_categories[g['group']]['required_contracts']}
                  for g in coverage.values()]
    labels = [{'operation': r['operation'], 'group': r['group'], 'status': 'whole_operation_open',
               'reference_cases': r['proof_cases'].split('; '), 'native_inventory_status': r['after'],
               'remaining': r['remaining']} for r in rows]
    for label in labels:
        if not set(label['reference_cases']) <= cases.keys():
            raise ValueError(f"unknown proof case for {label['operation']}")
    return {'schema_version': 1, 'integrity_status': 'passed', 'whole_library_l4': False,
            'fresh_kernel_replay': False, 'certification': 'coverage_and_static_lock_integrity_only',
            'counts': {'maturity_groups': len(group_rows), 'implementation_groups': len(categories),
                       'operation_labels': len(labels), 'research_cases': len(cases), 'native_helpers': len(helper_rows),
                       'helper_caller_file_associations': sum(len(h['callers']) for h in helper_rows),
                       'conditional_native_obligations': len(conditional), 'scoped_l4_paths': len(scoped_ids),
                       'whole_group_l4': 0, 'contract_locks': len(lock_data), 'source_binding_checks': checks},
            'maturity_groups': group_rows, 'implementation_groups': categories, 'operation_labels': labels,
            'native_helpers': helper_rows, 'conditional_native_obligations': [dict(x,status='open') for x in conditional.values()]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--require-complete', action='store_true', help='Fail if any whole-group L4 certification is open')
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    try:
        report = build()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        report = {'schema_version': 1, 'integrity_status': 'failed', 'whole_library_l4': False, 'error': str(exc)}
    (args.output / 'coverage.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    if report['integrity_status'] != 'passed':
        print(report['error'], file=sys.stderr)
        return 2
    with (args.output / 'operations.csv').open('w', encoding='utf-8', newline='') as f:
        fields = ['operation', 'group', 'status', 'native_inventory_status', 'remaining']
        writer = csv.DictWriter(f, fieldnames=fields, extrasaction='ignore')
        writer.writeheader(); writer.writerows(report['operation_labels'])
    print(json.dumps(report['counts'], indent=2))
    if args.require_complete and not report['whole_library_l4']:
        print('Whole-library L4 remains open; see coverage.json', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
