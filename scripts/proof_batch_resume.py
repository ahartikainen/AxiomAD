#!/usr/bin/env python3
"""Carry kernel-audited exploration results forward; retry unresolved targets.

The ledger is reviewable exploration evidence, not an official proof lock.
Never import compiled objects from an artifact. Required solved prerequisites
are rebuilt from the exact successful tactic, in a clean runner environment.
"""
from __future__ import annotations

import argparse
import copy
import json
from pathlib import Path, PurePosixPath
import shutil
import tempfile
import zipfile

import proof_batch as batch
import proof_batch_artifacts as artifacts


def digest(value):
    return batch.sha(json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode())


def spec(problem, template_hash):
    # Alternate candidates and execution budgets do not change the statement.
    return digest({'problem': {k: v for k, v in problem.items() if k not in ('candidates', 'timeout_seconds')},
                   'template_sha256': template_hash})


def read_member(z, name):
    path = PurePosixPath(name)
    if path.is_absolute() or '..' in path.parts or '\\' in name:
        raise ValueError('unsafe evidence path: ' + name)
    info = z.getinfo(name)
    if info.file_size > artifacts.MAX_JSON:
        raise ValueError('oversized evidence member: ' + name)
    return z.read(info)


def read_json(z, name):
    return json.loads(read_member(z, name))


def current_source(problem, candidate, root):
    return batch.render(batch.inside(root, problem['template']).read_text(encoding='utf-8'),
                        batch.candidate_body(candidate, root)).encode()


def entry_key(entry):
    return digest({k: entry[k] for k in ('spec_sha256', 'source_sha256', 'dependencies', 'context_sha256', 'theorem_type_sha256')})


def valid_entry(entry, problem, known, context, root):
    if problem.get('kind', 'lean') != 'lean' or entry.get('context_sha256') != context:
        return False
    candidate = entry.get('candidate')
    if candidate not in problem['candidates']:
        return False
    if entry.get('spec_sha256') != spec(problem, batch.file_sha(batch.inside(root, problem['template']))):
        return False
    if entry.get('source_sha256') != batch.sha(current_source(problem, candidate, root)):
        return False
    deps = problem.get('depends_on', [])
    return (all(d in known for d in deps)
            and entry.get('dependencies') == {d: known[d]['key'] for d in deps}
            and entry.get('key') == entry_key(entry))


def validate_state(state, manifest_path, problems, ordered, context, root):
    if state is None:
        return {}
    if state.get('schema_version') != 1 or state.get('manifest') != manifest_path:
        raise ValueError('resume ledger belongs to a different original manifest')
    # If non-batch code or toolchain changed, no prior result is reusable.
    if state.get('context_sha256') != context:
        return {}
    known = {}
    for pid in ordered:
        entry = state.get('solved', {}).get(pid)
        if entry and valid_entry(entry, problems[pid], known, context, root):
            known[pid] = entry
    return known


def shard_paths(path, temp):
    """Yield original shard ZIPs, not the collector's abbreviated summary."""
    info = artifacts.inspect_artifact(path)
    if info['kind'] == 'proof-batch':
        yield path, info
        return
    if info['kind'] != 'proof-batch-combined':
        raise ValueError('expected a proof-batch shard or combined Actions artifact')
    with tempfile.TemporaryDirectory(prefix='resume-', dir=temp) as folder:
        root = Path(folder)
        with zipfile.ZipFile(path) as outer:
            mp = root / 'bundle.manifest.json'
            mp.write_bytes(read_member(outer, 'bundle.manifest.json'))
            manifest = json.loads(mp.read_text(encoding='utf-8'))
            for part in manifest['parts']:
                name = part['name']
                if Path(name).name != name or '\\' in name:
                    raise ValueError('unsafe archive part name')
                with outer.open(name) as src, (root / name).open('xb') as dst:
                    shutil.copyfileobj(src, dst, artifacts.BUFFER)
        restored = root / 'restored.zip'
        receipt = artifacts.verify_bundle(mp, restore=restored)
        with zipfile.ZipFile(restored) as bundle:
            for i, row in enumerate(receipt['artifacts']):
                shard = root / f'shard-{i}.zip'
                with bundle.open(row['member']) as src, shard.open('xb') as dst:
                    shutil.copyfileobj(src, dst, artifacts.BUFFER)
                yield shard, artifacts.inspect_artifact(shard, allow_combined=False)
                shard.unlink()


def import_shard(path, info, problems, context, root, allow_legacy):
    """Re-read winner source and kernel audit, then bind dependency identities.

    A legacy plan lacks a non-batch tree fingerprint. It can only seed
    exploration explicitly, with all its original inputs still byte-identical.
    It can never provide official certification or an imported .olean.
    """
    summary, plan = info.get('summary'), info.get('plan')
    if not summary or not plan:
        return {}, []
    legacy = 'verification_context_sha256' not in plan
    if legacy and not allow_legacy:
        raise ValueError('legacy evidence lacks context fingerprint; use --allow-legacy explicitly')
    if not legacy and plan['verification_context_sha256'] != context:
        detail = ''
        if 'verification_context_files' in plan:
            _, local_files = batch.verification_context_snapshot(root)
            remote_files = plan['verification_context_files']
            changed = sorted(name for name in local_files.keys() | remote_files.keys()
                             if local_files.get(name) != remote_files.get(name))
            detail = (f'; differing tracked paths ({len(changed)}): ' + ', '.join(changed[:30])
                      if changed else '; context inventory matches but digest differs')
        raise ValueError('evidence verification context differs from checkout' + detail)
    toolchain = summary.get('toolchain', {})
    if (batch.LEAN_COMMIT not in toolchain.get('lean', '') or toolchain.get('mathlib') != batch.MATHLIB_REV):
        # Command-only or setup-failed shards cannot supply reusable Lean proofs.
        if any(r['status'] == 'proved' for r in summary['problems'].values()):
            raise ValueError('evidence toolchain differs')
        return {}, list(summary['problems'])
    known = {}
    artifact_sha = batch.file_sha(path)
    with zipfile.ZipFile(path) as z:
        inputs = {}
        for name, expected in plan['input_sha256'].items():
            raw = read_member(z, 'results/inputs/' + name)
            if batch.sha(raw) != expected:
                raise ValueError('archived input hash mismatch: ' + name)
            if legacy and batch.file_sha(batch.inside(root, name)) != expected:
                raise ValueError('legacy evidence inputs differ from checkout: ' + name)
            inputs[name] = raw
        old_manifest = json.loads(inputs[plan['manifest']])
        old = {p['id']: p for p in old_manifest['problems']}
        shard = plan['shards'][summary['shard']]
        if shard['index'] != summary['shard']:
            raise ValueError('invalid shard index')
        # The previous artifact's problem order is the dependency order.
        for pid in shard['problems']:
            row = summary['problems'][pid]
            p = problems.get(pid)
            if row['status'] != 'proved' or p is None or p.get('kind', 'lean') != 'lean':
                continue
            op = old[pid]
            if read_json(z, f'results/problems/{pid}/result.json') != row:
                raise ValueError('recorded result differs from summary: ' + pid)
            if read_json(z, f'results/problems/{pid}/problem.json') != op:
                raise ValueError('recorded problem differs from archived manifest: ' + pid)
            template_hash = batch.sha(inputs[op['template']])
            if spec(op, template_hash) != spec(p, batch.file_sha(batch.inside(root, p['template']))):
                continue
            if any(d not in known for d in p.get('depends_on', [])):
                continue
            winner_path = row['winner_path']
            if not winner_path.startswith(f'problems/{pid}/') or len(PurePosixPath(winner_path).parts) != 3:
                raise ValueError('winner path mismatch: ' + pid)
            prefix = 'results/' + winner_path + '/'
            winner = read_json(z, prefix + 'attempt.json')
            if (winner != read_json(z, f'results/problems/{pid}/solution.json')
                    or winner not in row['attempts'] or winner['status'] != 'proved'
                    or winner['id'] != row['winner'] or winner['path'] != winner_path
                    or winner['candidate'] not in op['candidates']):
                raise ValueError('winner evidence inconsistent: ' + pid)
            candidate = winner['candidate']
            if candidate not in p['candidates']:
                continue
            source = read_member(z, prefix + p['module'] + '.lean')
            if source != current_source(p, candidate, root) or batch.sha(source) != winner['source_sha256']:
                raise ValueError('winner source differs: ' + pid)
            if read_member(z, prefix + 'audited.lean.txt') != batch.instrument(source, p['theorems'], native_contracts=True):
                raise ValueError('audited source differs: ' + pid)
            log = read_member(z, prefix + 'lean.log')
            steps = winner['steps']
            if (len(steps) != 1 or steps[0]['status'] != 'passed' or steps[0]['returncode'] != 0
                    or steps[0]['log_sha256'] != batch.sha(log)):
                raise ValueError('winner command did not pass: ' + pid)
            audit = batch.audit_log(log.decode('utf-8'), p['theorems'], p['module'])
            if (audit != read_json(z, prefix + 'kernel-audit.json') or audit['unsafe']
                    or audit['compiler_generated_partial'] or audit['axioms'] != winner['axioms']):
                raise ValueError('winner kernel audit mismatch: ' + pid)
            types = {r['name']: batch.sha(json.dumps({k: r[k] for k in ('levels', 'type')}, sort_keys=True).encode())
                     for r in audit['kernel_declarations'] if r['name'] in p['theorems']}
            if set(types) != set(p['theorems']) or types != winner['theorem_type_sha256']:
                raise ValueError('winner theorem type hash mismatch: ' + pid)
            if p.get('support'):
                profile = p['support']
                _, scope = batch.SUPPORT[profile]
                lock = root / 'research' / 'verification' / scope / 'contracts.lock.json'
                support = read_json(z, f'results/support/{profile}/completed.json')
                if (summary.get('support', {}).get(profile) != 'passed' or support['status'] != 'passed'
                        or support['lock_sha256'] != batch.file_sha(lock)):
                    raise ValueError('native dependency lock mismatch: ' + pid)
            entry = {'candidate': candidate, 'spec_sha256': spec(p, template_hash),
                     'source_sha256': batch.sha(source), 'context_sha256': context,
                     'dependencies': {d: known[d]['key'] for d in p.get('depends_on', [])},
                     'theorem_type_sha256': types, 'axioms': audit['axioms'],
                     'evidence': {'run_id': summary['run_id'], 'run_attempt': summary['run_attempt'],
                                  'commit': summary['commit'], 'shard': summary['shard'],
                                  'artifact_sha256': artifact_sha, 'winner_path': winner_path,
                                  'lean_log_sha256': batch.sha(log), 'legacy_context_unbound': legacy,
                                  'toolchain': toolchain}}
            entry['key'] = entry_key(entry)
            known[pid] = entry
    return known, list(summary['problems'])


def prepare(manifest_path, evidence, *, previous=None, allow_legacy=False, root=batch.ROOT):
    root = Path(root).resolve()
    if batch.git('status', '--porcelain', '--untracked-files=no', root=root):
        raise ValueError('commit tracked changes before deriving retry')
    manifest_path = batch.inside(root, manifest_path).relative_to(root).as_posix()
    manifest, problems, ordered, sources = batch.load_manifest(manifest_path, root)
    if manifest.get('resume') is not None:
        raise ValueError('use the original full manifest, not a generated retry')
    context = batch.verification_context(root)
    known = validate_state(previous, manifest_path, problems, ordered, context, root)
    with tempfile.TemporaryDirectory(prefix='proof-resume-') as tmp:
        for path in evidence:
            for shard, info in shard_paths(Path(path), tmp):
                plan = info.get('plan') or {}
                if plan and plan.get('batch_id') != manifest['batch_id']:
                    raise ValueError('evidence belongs to a different batch')
                imported, attempted = import_shard(shard, info, problems, context, root, allow_legacy)
                # A newer failed replay invalidates a prior success; unattempted
                # independent results remain in the durable ledger.
                for pid in attempted:
                    known.pop(pid, None)
                known.update(imported)
    state = {'schema_version': 1, 'manifest': manifest_path, 'batch_id': manifest['batch_id'],
             'context_sha256': context, 'solved': known, 'certification': 'exploratory_only'}
    known = validate_state(state, manifest_path, problems, ordered, context, root)
    state['solved'] = known
    targets = [p for p in ordered if p not in known]
    needed = batch.closure(problems, targets)
    prerequisites = [p for p in ordered if p in needed and p in known]
    skipped = [p for p in ordered if p not in needed]
    state.update(total=len(ordered), unresolved=targets, replay_prerequisites=prerequisites, skipped=skipped)
    retry = None
    if targets:
        retry = copy.deepcopy(manifest)
        retry['problems'] = [copy.deepcopy(problems[p]) for p in ordered if p in needed]
        for p in retry['problems']:
            if p['id'] in known:
                p['candidates'] = [known[p['id']]['candidate']]
        retry['resume'] = {'original_manifest': manifest_path, 'context_sha256': context,
                           'state_sha256': digest(state), 'original_inputs_sha256': digest(sources),
                           'previously_proved': len(known), 'original_total': len(ordered),
                           'unresolved_targets': targets, 'replay_prerequisites': prerequisites, 'skipped': skipped,
                           'legacy_evidence_count': sum(e['evidence']['legacy_context_unbound'] for e in known.values())}
    return state, retry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', required=True, help='Original full committed manifest')
    parser.add_argument('--evidence', action='append', type=Path, default=[], help='Combined artifact or shard ZIP, oldest first; repeatable')
    parser.add_argument('--previous', type=Path, help='Previous cumulative ledger')
    parser.add_argument('--state', required=True, help='New ledger path in repository')
    parser.add_argument('--output', required=True, help='New reduced retry manifest path in repository')
    parser.add_argument('--allow-legacy', action='store_true', help='Explicitly seed exploration from an older plan without a context fingerprint')
    parser.add_argument('--set-current', action='store_true', help='Set current.txt to the new retry if work remains')
    args = parser.parse_args()
    try:
        previous = json.loads(args.previous.read_text(encoding='utf-8')) if args.previous else None
        state, retry = prepare(args.manifest, args.evidence, previous=previous, allow_legacy=args.allow_legacy)
        paths = [batch.inside(batch.ROOT, x) for x in (args.state, args.output)]
        if len(set(paths)) != 2 or any(p.exists() or not p.relative_to(batch.ROOT).as_posix().startswith(batch.BATCH_DIR) for p in paths):
            raise ValueError('state and retry must be new distinct paths under research/proof-batches/')
        for path in paths:
            path.parent.mkdir(parents=True, exist_ok=True)
        batch.write_json(paths[0], state)
        if retry is not None:
            retry['resume']['state_path'] = paths[0].relative_to(batch.ROOT).as_posix()
            batch.write_json(paths[1], retry)
            if args.set_current:
                batch.inside(batch.ROOT, batch.CURRENT).write_text(paths[1].relative_to(batch.ROOT).as_posix() + '\n', encoding='utf-8')
        print(json.dumps({'total': state['total'], 'previously_proved': len(state['solved']),
                          'unresolved': len(state['unresolved']), 'replay_prerequisites': len(state['replay_prerequisites']),
                          'skipped': len(state['skipped']), 'retry_created': retry is not None,
                          'certification': state['certification']}, indent=2))
    except (OSError, ValueError, KeyError, zipfile.BadZipFile) as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    main()
