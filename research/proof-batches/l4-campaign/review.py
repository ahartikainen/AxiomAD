#!/usr/bin/env python3
"""Review historical proof evidence against current batch sources and open scope.

This is deliberately NOT a kernel replay, native contract lock, or promotion.
In a different verification context the ledger remains historical evidence only.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import proof_batch as batch
import proof_batch_resume as resume
import plan

BASE = 'research/proof-batches/'


def load(root, name):
    return json.loads((root / (BASE + name)).read_text(encoding='utf-8'))


def historical_ledger(root=ROOT):
    receipt = load(root, 'l4-campaign/final-receipt.json')
    state = load(root, 'l4-bank-progress-final.json')
    context = receipt['verification_context_sha256']
    entries = receipt['verification_context_files']
    encoded = sorted(f"{v['mode']} {v['blob']} 0\t{k}".encode() for k, v in entries.items())
    if batch.sha(b'\0'.join(encoded)) != context:
        raise ValueError('archived context inventory digest mismatch')
    if (receipt['certification'] != 'exploratory_only'
            or state['certification'] != 'exploratory_only'
            or receipt['ledger_sha256'] != resume.digest(state)):
        raise ValueError('historical ledger receipt mismatch')
    path = BASE + 'l4-bank.json'
    manifest, problems, ordered, sources = batch.load_manifest(path, root)
    if resume.digest(sources) != receipt['original_inputs_sha256']:
        raise ValueError('master source changed; review evidence before using this historical mapping')
    known = resume.validate_state(state, path, problems, ordered, context, root)
    lean = {p for p in ordered if problems[p].get('kind', 'lean') == 'lean'}
    commands = set(ordered) - lean
    if (set(known) != lean or set(state['solved']) != lean
            or set(state['unresolved']) != commands
            or set(receipt['command_checks']) != commands
            or any(v != 'check_passed' for v in receipt['command_checks'].values())):
        raise ValueError('historical ledger or command results incomplete')
    return known, receipt


def map_support(mapping, known):
    if mapping['certification'] != 'planning_only' or mapping['integrity_status'] != 'passed':
        raise ValueError('invalid scope inventory')
    rows = mapping['work_items']
    ids = {r['id'] for r in rows}
    if len(ids) != len(rows) or len(rows) != mapping['total_work_items']:
        raise ValueError('duplicate or missing work items')
    if any(r['status'] != 'scope_closure_open' or r['evidence_scope'] != 'support_only_not_closure' for r in rows):
        raise ValueError('unexpected certification promotion in scope inventory')
    if any(not set(r['supporting_problem_ids']) <= known.keys() for r in rows):
        raise ValueError('unrecognized supporting proof')
    used = {p for r in rows for p in r['supporting_problem_ids']}
    dependents = Counter(d for r in rows for d in r['depends_on'])
    if not set(dependents) <= ids:
        raise ValueError('unknown work-item dependency')
    return {
        'work_items': len(rows),
        'items_with_historical_support': sum(bool(r['supporting_problem_ids']) for r in rows),
        'distinct_linked_historical_targets': len(used),
        'unlinked_historical_targets': sorted(known.keys() - used),
        'readiness_counts': dict(sorted(Counter(r['readiness'] for r in rows).items())),
        'shared_contracts': [dict(id=r['id'], direct_dependents=dependents[r['id']],
                                  depends_on=r['depends_on'], contract=r['contract'])
                             for r in rows if r['kind'] == 'shared_contract'],
        'missing_implementations': sorted(r['target'] for r in rows if r['kind'] == 'implementation_gap'),
        'scope_items': [dict(id=r['id'], status=r['status'], readiness=r['readiness'],
                             historical_support=r['supporting_problem_ids'], depends_on=r['depends_on'],
                             reviewed_sources=r['reviewed_sources'], contract=r['contract']) for r in rows],
    }


def build(root=ROOT, mapping=None):
    known, receipt = historical_ledger(root)
    current = batch.verification_context(root)
    mapping = plan.build(root) if mapping is None else mapping
    return dict(schema_version=1, integrity_status='passed', certification='planning_only',
                fresh_kernel_replay=False, whole_library_l4=False,
                historical_run=receipt['source_archive']['run_id'], historical_lean_targets=len(known),
                historical_context=receipt['verification_context_sha256'], current_context=current,
                matching_context=current == receipt['verification_context_sha256'],
                policy='Historical support is not native scope closure. No old proof is promoted or reused by this review.',
                **map_support(mapping, known))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = build()
    with args.output.open('x', encoding='utf-8') as f:
        json.dump(result, f, indent=2, sort_keys=True)
        f.write('\n')
    print(json.dumps({k: v for k, v in result.items() if k not in ('scope_items', 'unlinked_historical_targets', 'shared_contracts')}, indent=2))


if __name__ == '__main__':
    main()
