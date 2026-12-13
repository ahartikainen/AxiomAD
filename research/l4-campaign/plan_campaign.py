"""Dependency-ordered inventory for whole-library L4; never a certifier.

A passed planning report means every known obligation is retained and scheduled.
Neither historical evidence nor new reference proofs may close native obligations.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

READINESS = {
    'specification_review_required': 'specification',
    'implementation_required': 'implementation',
    'reference_and_native_derivatives_required': 'derivative',
    'numerical_provider_or_trace_proof_required': 'numerical',
    'native_correspondence_required': 'native',
    'shared_contract_required': 'shared',
    'certification_blocked': 'certification',
}

# Candidate links are deliberately not evidence of completed obligations.
STAGED = {
    'shared:shapes': ['Contracts.lean:cell_bounds', 'Contracts.lean:cell_injective',
                      'Contracts.lean:row_output_bounds', 'seeded.rs:matvec_plan'],
    'shared:memory': ['Contracts.lean:span_nonalias'],
    'shared:schedule': ['Contracts.lean:reverse_target_earlier',
                        'Contracts.lean:mask_reverse_pairing', 'seeded.rs:seeded_ad'],
    'shared:trace': ['Contracts.lean:workspace_variable_primal',
                     'Contracts.lean:workspace_variable_tangent'],
    'maturity:typed-ssa': ['seeded.rs:seeded_ad', 'Contracts.lean:workspace_variable_tangent'],
    'operation:prod:implementation': ['seeded.rs:reduction_plan', 'Contracts.lean:product_direction'],
    'operation:cumulative_sum:implementation': ['seeded.rs:reduction_plan', 'Contracts.lean:prefix_append'],
    'operation:mean:implementation': ['seeded.rs:reduction_plan', 'Contracts.lean:scaled_sum_direction'],
    'operation:sd:implementation': ['seeded.rs:reduction_plan', 'Contracts.lean:centered_square_direction'],
}


def indexed(rows):
    by_id = {}
    for row in rows:
        ident = row['id']
        if not isinstance(ident, str) or not ident or ident in by_id:
            raise ValueError(f'empty or duplicate obligation: {ident}')
        if row['status'] != 'scope_closure_open':
            raise ValueError(f'Unreviewed closure/promotion: {ident}')
        if row['readiness'] not in READINESS or not row['contract'].strip():
            raise ValueError(f'Unknown or missing contract: {ident}')
        deps = row['depends_on']
        if not isinstance(deps, list) or len(deps) != len(set(deps)):
            raise ValueError(f'Duplicate/invalid dependencies: {ident}')
        by_id[ident] = row
    if 'whole-library:l4' not in by_id:
        raise ValueError('Missing whole-library closure obligation')
    for ident, row in by_id.items():
        unknown = set(row['depends_on']) - by_id.keys()
        if unknown:
            raise ValueError(f'Unknown dependencies for {ident}: {sorted(unknown)}')
    return by_id


def waves(by_id):
    remaining = set(by_id)
    done = set()
    result = []
    while remaining:
        ready = sorted(i for i in remaining if set(by_id[i]['depends_on']) <= done)
        if not ready:
            raise ValueError(f'Cyclic obligations: {sorted(remaining)}')
        result.append(ready)
        done.update(ready)
        remaining.difference_update(ready)
    return result


def ancestors(by_id, root):
    seen = set()
    pending = [root]
    while pending:
        ident = pending.pop()
        if ident not in seen:
            seen.add(ident)
            pending.extend(by_id[ident]['depends_on'])
    return seen


def build(historical, live=None):
    baseline = indexed(historical)
    current = baseline if live is None else indexed(live)
    missing = baseline.keys() - current.keys()
    if missing:
        raise ValueError(f'Historical obligations disappeared: {sorted(missing)}')
    schedule = waves(current)
    # Any newly added/disconnected obligation remains explicitly unresolved;
    # it cannot disappear just because the old root does not depend on it.
    disconnected = sorted(current.keys() - ancestors(current, 'whole-library:l4'))
    changes = sorted(i for i in baseline if any(
        current[i][k] != baseline[i][k] for k in ('contract', 'depends_on', 'readiness', 'reviewed_sources')))
    counts = Counter(r['readiness'] for r in current.values())
    phase = {i: n for n, group in enumerate(schedule, 1) for i in group}
    items = []
    for ident in sorted(current, key=lambda i: (phase[i], i)):
        row = current[ident]
        items.append({**row, 'wave': phase[ident], 'workstream': READINESS[row['readiness']],
                      'staged_candidates': STAGED.get(ident, []),
                      'native_closure': 'unverified'})
    return {
        'schema_version': 1, 'integrity_status': 'passed',
        'certification': 'planning_only', 'whole_library_l4': False,
        'historical_obligations': len(baseline), 'open_obligations': len(current),
        'native_obligations_closed_by_this_plan': 0,
        'operation_labels': len({i.split(':')[1] for i in current if i.startswith('operation:')}),
        'readiness_counts': dict(sorted(counts.items())),
        'missing_implementations': sorted(i.split(':')[1] for i,r in current.items()
                                          if r['readiness'] == 'implementation_required'),
        'new_obligations': sorted(current.keys() - baseline.keys()),
        'changed_contracts': changes,
        'outside_whole_library_dependency_root': disconnected,
        'live_inventory_checked': live is not None,
        'waves': [{'wave': n, 'ids': ids} for n,ids in enumerate(schedule, 1)],
        'items': items,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--live', type=Path, help='Fresh output of the existing master review.py')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    raw = (HERE / 'historical-obligations.json').read_bytes()
    meta = json.loads((HERE / 'registration-baseline.json').read_text())
    if hashlib.sha256(raw).hexdigest() != meta['historical_obligations_sha256']:
        raise ValueError('Historical obligations checksum mismatch')
    live = None
    if args.live:
        report = json.loads(args.live.read_text())
        if report['integrity_status'] != 'passed' or report['certification'] != 'planning_only' or report['whole_library_l4'] is not False:
            raise ValueError('Live source is not an unpromoted inventory review')
        live = report['scope_items']
    result = build(json.loads(raw), live)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('x', encoding='utf-8') as f:
        json.dump(result, f, sort_keys=True, indent=2)
        f.write('\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('items','waves')}, indent=2))


if __name__ == '__main__':
    main()
