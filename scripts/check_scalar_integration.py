#!/usr/bin/env python3
"""Package fresh scalar closure evidence for review, never promote certification.

This is a proof-batch command verifier. It runs only after every declared
Lean prerequisite has succeeded in the current shard. No compiled object or
historical receipt is accepted as evidence for the new native context.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path

import proof_batch as batch
import proof_batch_resume as resume

MANIFEST = 'research/proof-batches/l4-scalar-integration-05.json'
PROFILE = 'rounded-classical'
GATE = 'scalar-closure-review'
SCOPE = 'research/proof-batches/l4-scalar-integration-05/scope.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'))


def verify_support(root, shard, summary, profile):
    """Bind the actual completed fresh replay, not just its advertised status."""
    _, scope = batch.SUPPORT[profile]
    lock_path = root / 'research' / 'verification' / scope / 'contracts.lock.json'
    lock = read_json(lock_path)
    folder = shard / 'support' / profile
    completed = read_json(folder / 'completed.json')
    report_path = folder / 'audit' / 'report.json'
    report = read_json(report_path)
    require(summary.get('support', {}).get(profile) == 'passed', 'native support not passed')
    require(completed.get('status') == 'passed' and completed.get('profile') == profile,
            'native support completion mismatch')
    require(completed.get('report_sha256') == batch.file_sha(report_path), 'native support report hash mismatch')
    require(completed.get('lock_sha256') == batch.file_sha(lock_path), 'native support lock hash mismatch')
    require(report.get('status') == 'passed' and report.get('contract_fingerprints') == lock,
            'native support did not reproduce the locked contracts')
    require(report.get('target_theorems') == completed.get('target_theorems') == len(lock['contracts']),
            'native support theorem inventory mismatch')
    require(report.get('public_theorem_extra_premises') == 0, 'native public premise audit missing')
    return {'profile': profile, 'lock_sha256': completed['lock_sha256'],
            'report_sha256': completed['report_sha256'], 'target_theorems': completed['target_theorems']}


def verify_winner(root, shard, problem, row, winner_path):
    """Re-read and validate the same winner source and audit as the resume gate."""
    pid = problem['id']
    require(row.get('status') == 'proved', 'not proved: ' + pid)
    winner_path = winner_path.resolve()
    expected = batch.inside(shard, row['winner_path']).resolve()
    require(winner_path == expected and winner_path.parent == shard / 'problems' / pid,
            'winner path mismatch: ' + pid)
    folder = winner_path.parent
    require(read_json(folder / 'problem.json') == problem, 'recorded problem mismatch: ' + pid)
    require(read_json(folder / 'result.json') == row, 'recorded result mismatch: ' + pid)
    winner = read_json(winner_path / 'attempt.json')
    require(winner == read_json(folder / 'solution.json') and winner in row['attempts']
            and winner['status'] == 'proved' and winner['id'] == row['winner']
            and winner['path'] == row['winner_path'] and winner['candidate'] in problem['candidates'],
            'winner record mismatch: ' + pid)
    module = problem['module']
    source = (winner_path / (module + '.lean')).read_bytes()
    require(source == resume.current_source(problem, winner['candidate'], root)
            and batch.sha(source) == winner['source_sha256'], 'winner source mismatch: ' + pid)
    require((winner_path / 'audited.lean.txt').read_bytes() == batch.instrument(source, problem['theorems'], native_contracts=True),
            'audited source mismatch: ' + pid)
    log = (winner_path / 'lean.log').read_bytes()
    steps = winner['steps']
    require(len(steps) == 1 and steps[0]['status'] == 'passed' and steps[0]['returncode'] == 0
            and steps[0]['log_sha256'] == batch.sha(log), 'winner Lean command mismatch: ' + pid)
    audit = batch.audit_log(log.decode('utf-8'), problem['theorems'], module)
    require(audit == read_json(winner_path / 'kernel-audit.json') and not audit['unsafe']
            and not audit['compiler_generated_partial'] and audit['axioms'] == winner['axioms'],
            'winner kernel audit mismatch: ' + pid)
    declarations = {r['name']: r for r in audit['kernel_declarations'] if r['name'] in problem['theorems']}
    types = {name: batch.sha(json.dumps({k: r[k] for k in ('levels', 'type')}, sort_keys=True).encode())
             for name, r in declarations.items()}
    require(set(types) == set(problem['theorems']) and types == winner['theorem_type_sha256'],
            'winner theorem type hash mismatch: ' + pid)
    return source, declarations, {'module': module, 'source_sha256': batch.sha(source),
                                  'candidate': winner['id'], 'theorem_type_sha256': types,
                                  'depends_on': problem.get('depends_on', []),
                                  'lean_log_sha256': batch.sha(log), 'axioms': winner['axioms']}


def verify_public_type(declaration, expected_refs):
    """The public result contracts must quantify only the input and code.

    This structural check complements the kernel and reviewed statement; it
    is not by itself a proof of semantic completeness or premise soundness.
    """
    typ = declaration['type']
    for binder in ('AxiomADResearch.NativeRoundedForward.Inputs', 'AxiomADResearch.NativeRoundedForward.Code'):
        require(isinstance(typ, list) and typ[0] == 'forall' and typ[2][0] == 'const'
                and typ[2][1] == '`' + binder, 'unexpected public binder: ' + binder)
        typ = typ[3]
    require(typ[0] != 'forall', 'additional public premise')
    require(set(expected_refs) <= set(declaration['type_references']), 'missing public contract reference')


def review(root, paths):
    root = root.resolve()
    manifest, problems, order, inputs = batch.load_manifest(MANIFEST, root)
    expected = [pid for pid in order if problems[pid].get('kind', 'lean') == 'lean']
    require(set(paths) == set(expected) == set(problems[GATE]['depends_on']), 'incomplete closure evidence dependencies')
    shards = {p.resolve().parents[2] for p in paths.values()}
    require(len(shards) == 1, 'closure evidence spans multiple shards')
    shard = shards.pop()
    plan, summary = read_json(shard / 'plan.json'), read_json(shard / 'summary.json')
    require(plan == batch.make_plan(MANIFEST, shards=len(plan['shards']), root=root), 'closure plan differs from checkout')
    require(plan['input_sha256'] == inputs and set(plan['selected']) == set(problems), 'closure plan is incomplete')
    require(summary['commit'] == plan['commit'] and summary['batch_id'] == manifest['batch_id'], 'closure summary identity mismatch')
    require(batch.LEAN_COMMIT in summary['toolchain']['lean'] and summary['toolchain']['mathlib'] == batch.MATHLIB_REV,
            'closure toolchain mismatch')
    require(all(problems[pid].get('support') == PROFILE for pid in expected), 'mixed closure support profiles')
    support = verify_support(root, shard, summary, PROFILE)
    for name, expected_hash in inputs.items():
        require(batch.file_sha(batch.inside(shard / 'inputs', name)) == expected_hash,
                'archived input mismatch: ' + name)
    scope = read_json(batch.inside(root, SCOPE))
    require(scope['certification'] == 'candidate_only' and not scope['whole_library_l4'], 'invalid scope declaration')
    sources, rows, declarations = {}, {}, {}
    for pid in expected:
        source, decl, record = verify_winner(root, shard, problems[pid], summary['problems'][pid], paths[pid])
        sources[record['module'] + '.lean'] = source
        rows[pid] = record
        declarations.update(decl)
    for name, refs in scope['public_contracts'].items():
        verify_public_type(declarations[name], refs)
    for group in scope['closure_groups'].values():
        require(set(group) <= set(rows), 'missing required closure target')
    return {'schema_version': 1, 'status': 'ready_for_scope_review', 'certification': 'candidate_only',
            'whole_library_l4': False, 'batch_id': manifest['batch_id'], 'commit': plan['commit'],
            'context_sha256': plan['verification_context_sha256'], 'run_id': summary['run_id'],
            'run_attempt': summary['run_attempt'], 'support': support, 'proved_targets': len(rows),
            'scope': scope, 'scope_sha256': batch.file_sha(root / SCOPE), 'proofs': rows}, sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    paths = {pid: Path(path) for pid, path in json.loads(os.environ['PROOF_BATCH_DEPENDENCIES']).items()}
    report, sources = review(batch.ROOT, paths)
    report_path = args.output / 'closure-review.json'
    source_dir = args.output / 'closure-sources'
    if args.verify:
        require(read_json(report_path) == report, 'closure review changed')
        require(set(p.name for p in source_dir.iterdir()) == set(sources), 'closure source inventory changed')
        for name, source in sources.items():
            require((source_dir / name).read_bytes() == source, 'closure source changed: ' + name)
    else:
        source_dir.mkdir(parents=True, exist_ok=False)
        for name, source in sources.items():
            (source_dir / name).write_bytes(source)
        batch.write_json(report_path, report)
    print(f"PASS: {report['proved_targets']} fresh proofs packaged; candidate scope only")


if __name__ == '__main__':
    main()
