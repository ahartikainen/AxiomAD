#!/usr/bin/env python3
"""Collect immutable Actions evidence, split archives, and safely prune artifacts.

Uses authenticated GitHub CLI (locally or in the isolated Actions collector).
Deletion requires a verified durable copy; local pruning also requires --sent.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unicodedata
import zipfile

from proof_batch import PASS, file_sha, now, write_json

REPO = re.compile(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z')
# The optional subject/hash label is descriptive; legacy artifacts remain valid.
BATCH_PREFIX = r'axiomad-proof-batch-(?:[a-z0-9]+(?:-[a-z0-9]+)*--[0-9a-f]{12}--)?'
BATCH_NAME = re.compile(BATCH_PREFIX + r'(\d+)-(\d+)-s(\d+)\Z')
# Only the outer combined artifact may carry the new ZIP marker.
COMBINED_NAME = re.compile(r'(?:zip-)?' + BATCH_PREFIX + r'(\d+)-(\d+)-combined\Z')
ROUND141_NAME = re.compile(r'round141-standard-(\d+)-(\d+)\Z')
BUFFER = 1024 * 1024
MAX_JSON = 64 * 1024 * 1024


def artifact_label(subject, commit):
    """Filesystem-safe readable label for the checked-out Git commit."""
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise ValueError('artifact label requires the full checked-out Git SHA')
    ascii_subject = unicodedata.normalize('NFKD', subject).encode('ascii', 'ignore').decode('ascii')
    slug = re.sub(r'[^a-z0-9]+', '-', ascii_subject.lower()).strip('-')[:64].rstrip('-')
    return f'axiomad-proof-batch-{slug or "commit"}--{commit[:12]}'


def artifact_prefix(subject, commit, run, attempt):
    if run < 1 or attempt < 1:
        raise ValueError('invalid artifact run or attempt')
    return f'{artifact_label(subject, commit)}--{run}-{attempt}'


def require_artifact_prefix(prefix, commit, run, attempt):
    """Bind the descriptive prefix to the actual commit and run, including old names."""
    legacy = f'axiomad-proof-batch-{run}-{attempt}'
    if prefix is None or prefix == legacy:
        return legacy
    # The internal prefix continues to identify unprefixed individual shards.
    parsed = BATCH_NAME.fullmatch(prefix + '-s0')
    if (parsed is None or not re.fullmatch(r'[0-9a-f]{40}', commit)
            or not prefix.endswith(f'--{commit[:12]}--{run}-{attempt}')
            or len(prefix.split('--')[0].removeprefix('axiomad-proof-batch-')) > 64):
        raise ValueError('artifact label differs from commit/run/attempt')
    return prefix


def require_repo(repo):
    if not REPO.fullmatch(repo):
        raise ValueError('repository must be OWNER/REPO')
    return repo


def gh_json(endpoint, *, paginate=False):
    cmd = ['gh', 'api', '--method', 'GET', endpoint]
    if paginate:
        cmd += ['--paginate', '--slurp']
    return json.loads(subprocess.check_output(cmd))


def gh_download(repo, aid, path):
    with Path(path).open('xb') as f:
        subprocess.run(['gh', 'api', '--method', 'GET', f'repos/{repo}/actions/artifacts/{aid}/zip'],
                       stdout=f, check=True)


def archive_json(z, name):
    try:
        info = z.getinfo(name)
    except KeyError:
        return None
    if info.file_size > MAX_JSON:
        raise ValueError(f'oversized summary JSON: {name}')
    return json.loads(z.read(info))


def inspect_artifact(path, *, allow_combined=True):
    """Keep raw artifacts, never extract untrusted archive paths."""
    with zipfile.ZipFile(path) as z:
        if len(set(z.namelist())) != len(z.namelist()):
            raise ValueError(f'duplicate ZIP entries: {path}')
        bad = z.testzip()
        if bad:
            raise ValueError(f'corrupt ZIP member: {bad}')
        if 'collection.json' in z.namelist():
            if not allow_combined:
                raise ValueError('nested combined artifact is not a shard')
            return inspect_combined(z)
        # upload-artifact preserves paths relative to its single evidence root.
        summary = archive_json(z, 'results/summary.json') or archive_json(z, 'summary.json')
        plan = archive_json(z, 'plan.json') or archive_json(z, 'results/plan.json')
        status = archive_json(z, 'workflow-status.json')
        marker = archive_json(z, 'results/completed.json') or archive_json(z, 'completed.json')
        support_timings = {}
        for name in z.namelist():
            if re.fullmatch(r'results/support/[a-z0-9-]+/setup\.json', name):
                row = archive_json(z, name)
                if isinstance(row, dict):
                    support_timings[name.split('/')[2]] = {'seconds': row.get('seconds'), 'status': row.get('status')}
        setup_rows = archive_json(z, 'results/setup.json') or []
        auditor_setup_seconds = round(sum(row.get('seconds', 0) or 0 for row in setup_rows), 3) if isinstance(setup_rows, list) and setup_rows else None
        if summary is not None:
            if plan is not None:
                shard = plan['shards'][summary['shard']]
                if (summary['commit'] != plan['commit'] or summary['batch_id'] != plan['batch_id']
                        or summary['shards'] != len(plan['shards'])
                        or set(summary['problems']) != set(shard['problems'])):
                    raise ValueError('artifact summary differs from its plan')
            if marker is not None:
                summary_name = 'results/summary.json' if 'results/summary.json' in z.namelist() else 'summary.json'
                observed = hashlib.sha256(z.read(summary_name)).hexdigest()
                if (marker.get('summary_sha256') != observed or marker.get('status') != 'passed'
                        or summary.get('status') != 'passed'
                        or not summary.get('problems')
                        or any(p.get('status') not in PASS for p in summary['problems'].values())
                        or any(marker.get(k) != summary.get(k) for k in ('batch_id', 'commit', 'run_id', 'run_attempt', 'shard'))):
                    raise ValueError('invalid proof batch completion marker')
            return {'kind': 'proof-batch', 'summary': summary, 'plan': plan,
                    'workflow_status': status, 'completion_marker_valid': marker is not None,
                    'native_support_timings': support_timings, 'auditor_setup_seconds': auditor_setup_seconds}
        if status is not None or plan is not None:
            return {'kind': 'proof-batch', 'summary': None, 'plan': plan,
                    'workflow_status': status, 'completion_marker_valid': False,
                    'native_support_timings': support_timings, 'auditor_setup_seconds': auditor_setup_seconds}
        status = archive_json(z, 'evidence/round141-status.json')
        marker = archive_json(z, 'evidence/round141-completed.json')
        if status is not None:
            if marker is not None:
                for name, digest in marker['sha256'].items():
                    entry = 'evidence/' + name if name in ('contracts.lock.json', 'rust-tests.log') else name
                    with z.open(entry) as f:
                        if hashlib.file_digest(f, 'sha256').hexdigest() != digest:
                            raise ValueError('Round 141 evidence checksum mismatch: ' + name)
                if marker.get('status') != 'passed':
                    raise ValueError('invalid Round 141 completion marker')
            return {'kind': 'round141', 'workflow_status': status,
                    'completion_marker_valid': marker is not None, 'marker': marker}
        return {'kind': 'other', 'completion_marker_valid': False}


def record_artifact(path, *, repo=None, metadata=None, run=None):
    path = Path(path)
    digest = file_sha(path)
    details = inspect_artifact(path)
    row = {'name': path.name, 'bytes': path.stat().st_size, 'sha256': digest, 'inspection': details}
    if metadata is not None:
        expected = metadata.get('digest')
        if expected and expected != 'sha256:' + digest:
            raise ValueError(f'GitHub artifact digest mismatch: {metadata["id"]}')
        name = metadata['name']
        parsed = BATCH_NAME.fullmatch(name) or ROUND141_NAME.fullmatch(name) or COMBINED_NAME.fullmatch(name)
        if parsed is None or int(parsed[1]) != run:
            raise ValueError(f'artifact name/run mismatch: {name}')
        if (metadata.get('workflow_run') or {}).get('id', run) != run:
            raise ValueError(f'artifact metadata/run mismatch: {name}')
        if bool(COMBINED_NAME.fullmatch(name)) != (details['kind'] == 'proof-batch-combined'):
            raise ValueError(f'artifact kind/name mismatch: {name}')
        status = details.get('summary') or details.get('workflow_status') or {}
        if str(status.get('run_id')) != str(run) or str(status.get('run_attempt')) != parsed[2]:
            raise ValueError(f'artifact evidence/run mismatch: {name}')
        if BATCH_NAME.fullmatch(name) and int(status.get('shard', -1)) != int(parsed[3]):
            raise ValueError(f'artifact evidence/shard mismatch: {name}')
        if (BATCH_NAME.fullmatch(name) or COMBINED_NAME.fullmatch(name)) and '--' in name:
            require_artifact_prefix(name.removeprefix('zip-').rsplit('-', 1)[0],
                                    status.get('commit', ''), run, int(parsed[2]))
        row.update(repository=repo, artifact_id=int(metadata['id']), run_id=run,
                   name=name, remote_digest=expected, remote_created_at=metadata.get('created_at'),
                   remote_size=metadata.get('size_in_bytes'), run_attempt=int(parsed[2]))
    return row


def elapsed_seconds(start, end):
    if not start or not end:
        return None
    try:
        delta = (dt.datetime.fromisoformat(end.replace('Z', '+00:00')) -
                 dt.datetime.fromisoformat(start.replace('Z', '+00:00'))).total_seconds()
        return round(delta, 3) if delta >= 0 else None
    except (ValueError, TypeError, AttributeError):
        return None


def duration(row):
    return row.get('elapsed_seconds', elapsed_seconds(row.get('started_at'), row.get('finished_at')))


def aggregate(records, run_info=None):
    """Never merge different attempts or treat a missing shard as successful."""
    batches = {}
    # A verified combined artifact may coexist with its original shards.
    # Expand only for reporting; deletion receipts still bind outer artifact IDs.
    evidence = {}
    # Prefer the embedded view, which carries the reproduced plan even if a
    # shard failed before writing its own plan.
    for record in sorted(records, key=lambda r: 'embedded_records' not in r['inspection']):
        for r in record['inspection'].get('embedded_records', [record]):
            evidence.setdefault(r['sha256'], r)
    for r in evidence.values():
        info = r['inspection']
        if info['kind'] != 'proof-batch':
            continue
        s = info.get('summary') or info.get('workflow_status') or {}
        plan = info.get('plan') or {}
        key = (str(s.get('run_id', r.get('run_id', 'unknown'))), str(s.get('run_attempt', r.get('run_attempt', 'unknown'))),
               str(s.get('commit', plan.get('commit', 'unknown'))), str(s.get('batch_id', plan.get('batch_id', 'unknown'))))
        group = batches.setdefault(key, {'run_id': key[0], 'run_attempt': key[1], 'commit': key[2], 'batch_id': key[3],
                                         'expected_shards': len(plan.get('shards', [])) or s.get('shards'),
                                         'shards': [], 'problems': {}, 'planned': plan.get('selected', [pid for shard in plan.get('shards', []) for pid in shard['problems']])})
        if plan.get('resume') is not None:
            if group.setdefault('resume', plan['resume']) != plan['resume']:
                raise ValueError('inconsistent retry metadata within one batch')
        if plan.get('context_recovery') is not None:
            if group.setdefault('context_recovery', plan['context_recovery']) != plan['context_recovery']:
                raise ValueError('inconsistent context recovery metadata within one batch')
        shard = s.get('shard', 'unknown')
        group['shards'].append({'shard': shard, 'artifact': r['name'], 'status': s.get('status', s.get('batch_status', 'unknown')),
                                'completion_marker_valid': info['completion_marker_valid'],
                                'elapsed_seconds': duration(s),
                                'native_support_timings': info.get('native_support_timings', {}),
                                'auditor_setup_seconds': info.get('auditor_setup_seconds')})
        for pid, row in s.get('problems', {}).items():
            if pid in group['problems']:
                raise ValueError(f'duplicate problem in one batch attempt: {pid}')
            group['problems'][pid] = {'status': row['status'], 'winner': row.get('winner'),
                                       'winner_path': row.get('winner_path'), 'blocked_by': row.get('blocked_by'),
                                       'attempts': len(row.get('attempts', [])), 'artifact': r['name'],
                                       **({'resume_role': row['resume_role']} if 'resume_role' in row else {}),
                                       'elapsed_seconds': duration(row),
                                       'attempt_seconds': round(sum(duration(a) or 0 for a in row.get('attempts', [])), 3),
                                       'command_seconds': round(sum(step.get('seconds', 0) or 0 for a in row.get('attempts', []) for step in a.get('steps', [])), 3)}
    for group in batches.values():
        expected = group['expected_shards']
        seen = {s['shard'] for s in group['shards']}
        group['missing_shards'] = sorted(set(range(expected)) - seen) if isinstance(expected, int) else None
        group['status'] = ('passed' if isinstance(expected, int) and not group['missing_shards']
                           and len(group['shards']) == expected and all(s['completion_marker_valid'] for s in group['shards'])
                           else 'incomplete')
        group['counts'] = {s: sum(r['status'] == s for r in group['problems'].values())
                           for s in ('proved', 'check_passed', 'failed', 'blocked', 'not_run', 'running')}
        if 'resume' in group:
            group['incremental_counts'] = {
                'skipped_previously_proved': len(group['resume']['skipped']),
                'new_targets_proved': sum(group['problems'].get(p, {}).get('status') in PASS for p in group['resume']['unresolved_targets']),
                'prerequisites_replayed': sum(group['problems'].get(p, {}).get('status') in PASS for p in group['resume']['replay_prerequisites']),
            }
        group['total_shard_execution_seconds'] = round(sum(s['elapsed_seconds'] or 0 for s in group['shards']), 3)
        group['total_attempt_seconds'] = round(sum(p['attempt_seconds'] for p in group['problems'].values()), 3)
        group['retry_problems'] = sorted(set(group['planned']) - {pid for pid, row in group['problems'].items() if row['status'] in PASS}
                                         | {pid for pid, row in group['problems'].items() if row['status'] not in PASS})
    return {'schema_version': 1, 'runs': run_info or [], 'batches': list(batches.values()),
            'artifacts': [{k: v for k, v in r.items() if k != 'inspection'} | {'kind': r['inspection']['kind'], 'completion_marker_valid': r['inspection']['completion_marker_valid']} for r in records]}


def split_archive(archive, limit):
    archive = Path(archive)
    if limit <= 0 or limit > 150_000_000:
        raise ValueError('part size must be positive and at most 150 MB')
    total = archive.stat().st_size
    if total <= limit:
        return [{'name': archive.name, 'bytes': total, 'sha256': file_sha(archive)}]
    parts = []
    with archive.open('rb') as src:
        while src.tell() < total:
            part = archive.with_name(archive.name + f'.part-{len(parts):04d}')
            with part.open('xb') as dst:
                remaining = min(limit, total-src.tell())
                while remaining:
                    data = src.read(min(BUFFER, remaining))
                    if not data:
                        raise ValueError('archive truncated while splitting')
                    dst.write(data); remaining -= len(data)
            parts.append({'name': part.name, 'bytes': part.stat().st_size, 'sha256': file_sha(part)})
    return parts


def create_bundle(out, paths, records, *, limit=150_000_000, run_info=None):
    out = Path(out)
    if not records or len(paths) != len(records):
        raise ValueError('no complete artifact downloads to collect')
    if len({r.get('artifact_id') for r in records if 'artifact_id' in r}) != sum('artifact_id' in r for r in records):
        raise ValueError('duplicate remote artifact IDs')
    summary = aggregate(records, run_info)
    archive = out / 'proof-batches.zip'
    receipt = {'schema_version': 1, 'created_at': now(), 'artifacts': [], 'runs': run_info or []}
    with zipfile.ZipFile(archive, 'x', compression=zipfile.ZIP_STORED, allowZip64=True) as z:
        for i, (path, row) in enumerate(zip(paths, records)):
            # ID/index-based names, not paths from remote input.
            member = f'artifacts/{i:04d}-{row.get("artifact_id", "local")}.zip'
            entry = {k: v for k, v in row.items() if k != 'inspection'} | {'member': member}
            receipt['artifacts'].append(entry)
            z.write(path, member)
        z.writestr('receipt.json', json.dumps(receipt, indent=2, sort_keys=True) + '\n')
        z.writestr('combined-summary.json', json.dumps(summary, indent=2, sort_keys=True) + '\n')
    write_json(out / 'combined-summary.json', summary)
    whole = {'name': archive.name, 'bytes': archive.stat().st_size, 'sha256': file_sha(archive)}
    parts = split_archive(archive, limit)
    manifest = {'schema_version': 1, 'archive': whole, 'parts': parts, 'receipt': receipt}
    write_json(out / 'bundle.manifest.json', manifest)
    # Verify the exact parts and nested archive hashes before removing the
    # unsplit duplicate. No GitHub artifact is touched here.
    verify_bundle(out / 'bundle.manifest.json')
    if len(parts) > 1:
        archive.unlink()
    return manifest


def safe_part(directory, name):
    if not isinstance(name, str) or Path(name).name != name or name in ('', '.', '..'):
        raise ValueError('invalid bundle part name')
    path = directory / name
    if path.is_symlink() or not path.is_file():
        raise ValueError('missing or unsafe bundle part: ' + name)
    return path


def join_parts(manifest_path, manifest, output):
    directory = Path(manifest_path).resolve().parent
    parts = manifest['parts']
    if not parts or len({p['name'] for p in parts}) != len(parts):
        raise ValueError('empty or duplicate part list')
    combined = hashlib.sha256(); size = 0
    for part in parts:
        path = safe_part(directory, part['name'])
        if path.stat().st_size != part['bytes'] or part['bytes'] > 150_000_000:
            raise ValueError('part size mismatch: ' + part['name'])
        digest = hashlib.sha256()
        with path.open('rb') as f:
            while data := f.read(BUFFER):
                digest.update(data); combined.update(data); size += len(data)
                if output is not None:
                    output.write(data)
        if digest.hexdigest() != part['sha256']:
            raise ValueError('part checksum mismatch: ' + part['name'])
    if size != manifest['archive']['bytes'] or combined.hexdigest() != manifest['archive']['sha256']:
        raise ValueError('whole archive checksum mismatch')


def inspect_bundle_zip(path, manifest):
    with zipfile.ZipFile(path) as z:
        receipt = archive_json(z, 'receipt.json')
        if receipt != manifest['receipt']:
            raise ValueError('bundle receipt differs from embedded receipt')
        if len(set(z.namelist())) != len(z.namelist()):
            raise ValueError('duplicate bundle members')
        members = {a['member'] for a in receipt['artifacts']}
        if len(members) != len(receipt['artifacts']) or set(z.namelist()) != members | {'receipt.json', 'combined-summary.json'}:
            raise ValueError('unexpected or missing bundle members')
        for row in receipt['artifacts']:
            with z.open(row['member']) as f:
                if z.getinfo(row['member']).file_size != row['bytes'] or hashlib.file_digest(f, 'sha256').hexdigest() != row['sha256']:
                    raise ValueError('bundled artifact checksum mismatch: ' + row['member'])
        archive_json(z, 'combined-summary.json')
    return receipt


def verify_bundle(manifest_path, restore=None):
    manifest_path = Path(manifest_path).resolve()
    manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    if manifest.get('schema_version') != 1:
        raise ValueError('unsupported bundle manifest')
    if restore is not None:
        restore = Path(restore).resolve()
        # Never unlink an existing user file on an exclusive-open failure.
        f = restore.open('xb')
        try:
            with f:
                join_parts(manifest_path, manifest, f)
            return inspect_bundle_zip(restore, manifest)
        except BaseException:
            restore.unlink()
            raise
    if len(manifest['parts']) == 1:
        join_parts(manifest_path, manifest, None)
        return inspect_bundle_zip(safe_part(manifest_path.parent, manifest['parts'][0]['name']), manifest)
    with tempfile.TemporaryDirectory(prefix='axiomad-bundle-verify-', dir=manifest_path.parent) as temp:
        path = Path(temp) / 'verified.zip'
        with path.open('xb') as f:
            join_parts(manifest_path, manifest, f)
        return inspect_bundle_zip(path, manifest)


def inspect_combined(z):
    """Verify a collector's outer artifact and recover shard evidence for reports.

    Never pass nested deletion IDs to the caller's outer artifact receipt.
    Materialize only explicitly named files, never extract arbitrary ZIP paths.
    """
    collection = archive_json(z, 'collection.json')
    manifest = archive_json(z, 'bundle.manifest.json')
    plan = archive_json(z, 'plan.json')
    if not collection or not manifest or not plan:
        raise ValueError('combined artifact lacks collection, plan or bundle manifest')
    if (collection['commit'] != plan['commit'] or collection['batch_id'] != plan['batch_id']
            or hashlib.sha256(z.read('plan.json')).hexdigest() != collection['plan_sha256']):
        raise ValueError('combined artifact plan mismatch')
    expected = set(range(len(plan['shards'])))
    if set(collection['expected_shards']) != expected:
        raise ValueError('combined artifact expected shards mismatch')
    embedded = []
    with tempfile.TemporaryDirectory(prefix='axiomad-combined-') as tmp:
        root = Path(tmp)
        mp = root / 'bundle.manifest.json'
        mp.write_bytes(z.read('bundle.manifest.json'))
        for part in manifest['parts']:
            name = part['name']
            if Path(name).name != name or name in ('', '.', '..'):
                raise ValueError('invalid combined artifact part name')
            info = z.getinfo(name)
            if info.file_size != part['bytes'] or info.file_size > 150_000_000:
                raise ValueError('combined artifact part size mismatch')
            with z.open(info) as src, (root / name).open('xb') as dst:
                shutil.copyfileobj(src, dst, BUFFER)
        restored = root / 'restored.zip'
        receipt = verify_bundle(mp, restore=restored)
        with zipfile.ZipFile(restored) as bundle:
            if archive_json(bundle, 'combined-summary.json') != archive_json(z, 'combined-summary.json'):
                raise ValueError('combined summary differs from verified bundle')
            seen = set()
            for i, row in enumerate(receipt['artifacts']):
                path = root / f'shard-{i}.zip'
                with bundle.open(row['member']) as src, path.open('xb') as dst:
                    shutil.copyfileobj(src, dst, BUFFER)
                details = inspect_artifact(path, allow_combined=False)
                status = details.get('summary') or details.get('workflow_status') or {}
                shard = status.get('shard')
                if (details['kind'] != 'proof-batch' or shard not in expected or shard in seen
                        or str(status.get('run_id')) != str(collection['run_id'])
                        or str(status.get('run_attempt')) != str(collection['run_attempt'])
                        or status.get('commit') != collection['commit']
                        or details.get('plan') not in (None, plan)):
                    raise ValueError('combined artifact contains inconsistent shard')
                seen.add(shard)
                details['plan'] = plan
                embedded.append({**row, 'inspection': details})
                path.unlink()
    if (set(collection['collected_shards']) != seen
            or set(collection['missing_shards']) != expected - seen
            or collection['all_shards_collected'] != (seen == expected)):
        raise ValueError('combined artifact coverage mismatch')
    return {'kind': 'proof-batch-combined', 'workflow_status': collection,
            'completion_marker_valid': seen == expected and all(r['inspection']['completion_marker_valid'] for r in embedded),
            'embedded_records': embedded}


def collect(repo, runs, out, *, limit, include_round141=False):
    require_repo(repo)
    out = Path(out).resolve(); out.mkdir(parents=True, exist_ok=False)
    records, paths, run_info = [], [], []
    with tempfile.TemporaryDirectory(prefix='downloads-', dir=out) as temp:
        for run in sorted(set(runs)):
            info = gh_json(f'repos/{repo}/actions/runs/{run}')
            if info['status'] != 'completed':
                raise ValueError(f'run {run} is not completed; collect after it finishes')
            run_info.append({k: info.get(k) for k in ('id', 'run_attempt', 'head_sha', 'status', 'conclusion', 'html_url')})
            pages = gh_json(f'repos/{repo}/actions/runs/{run}/artifacts?per_page=100', paginate=True)
            matching = []
            for page in pages:
                for a in page['artifacts']:
                    if BATCH_NAME.fullmatch(a['name']) or COMBINED_NAME.fullmatch(a['name']) or (include_round141 and ROUND141_NAME.fullmatch(a['name'])):
                        matching.append(a)
            if not matching:
                raise ValueError(f'no matching proof-batch artifacts for run {run}')
            for a in matching:
                if a['expired']:
                    raise ValueError(f'artifact expired: {a["id"]}')
                path = Path(temp) / f'{a["id"]}.zip'
                gh_download(repo, int(a['id']), path)
                records.append(record_artifact(path, repo=repo, metadata=a, run=run)); paths.append(path)
                print(f'Downloaded and verified {a["name"]} ({path.stat().st_size} bytes)', flush=True)
        return create_bundle(out, paths, records, limit=limit, run_info=run_info)


def prune(manifest_path, *, execute=False, sent=False, artifact_ids=None):
    """Only delete the exact immutable IDs in a verified local receipt."""
    receipt = verify_bundle(manifest_path)
    remote = [r for r in receipt['artifacts'] if 'artifact_id' in r]
    if not remote:
        raise ValueError('receipt has no remote artifact IDs (offline pack cannot delete GitHub artifacts)')
    if artifact_ids:
        if not set(artifact_ids) <= {r['artifact_id'] for r in remote}:
            raise ValueError('requested artifact ID is not in verified receipt')
        remote = [r for r in remote if r['artifact_id'] in artifact_ids]
    if execute and not sent:
        raise ValueError('deletion requires --sent to acknowledge evidence was sent/reviewed')
    for row in remote:
        print(f'{"DELETE" if execute else "DRY RUN"} {row["repository"]} artifact {row["artifact_id"]} {row["name"]}', flush=True)
    if not execute:
        return
    ledger = Path(manifest_path).resolve().parent / ('deleted-' + now().replace(':', '-') + '.json')
    delete_verified_records(remote, ledger)


def delete_verified_records(remote, ledger):
    """Preflight exact identities; caller must first verify a durable replacement."""
    # Preflight ALL exact IDs before issuing any deletion. Never delete runs,
    # never use an age/name wildcard, never infer an ID from a filename.
    for row in remote:
        repo = require_repo(row['repository']); aid = int(row['artifact_id'])
        endpoint = f'repos/{repo}/actions/artifacts/{aid}'
        a = gh_json(endpoint)
        if (a['id'] != aid or a['name'] != row['name'] or a.get('expired')
                or (a.get('workflow_run') or {}).get('id') != row['run_id']
                or a.get('size_in_bytes') != row['remote_size']
                or a.get('created_at') != row['remote_created_at']
                or a.get('digest') != row['remote_digest']):
            raise ValueError(f'remote artifact metadata changed: {aid}; refusing deletion')
    deleted = []
    try:
        for row in remote:
            subprocess.run(['gh', 'api', '--method', 'DELETE', f'repos/{row["repository"]}/actions/artifacts/{row["artifact_id"]}'], check=True)
            deleted.append({'repository': row['repository'], 'artifact_id': row['artifact_id'], 'name': row['name'], 'deleted_at': now()})
            write_json(ledger, {'deleted': deleted, 'requested': len(remote), 'complete': len(deleted) == len(remote)})
    finally:
        write_json(ledger, {'deleted': deleted, 'requested': len(remote), 'complete': len(deleted) == len(remote)})


def clean_local(manifest_path, *, execute=False, sent=False):
    manifest_path = Path(manifest_path).resolve()
    verify_bundle(manifest_path)
    manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    if execute and not sent:
        raise ValueError('local removal requires --sent')
    for part in manifest['parts']:
        path = safe_part(manifest_path.parent, part['name'])
        print(f'{"REMOVE" if execute else "DRY RUN"} {path}')
        if execute:
            path.unlink()
    # Keep manifest and summary, but they alone cannot authorize later remote deletion.


def main():
    p = argparse.ArgumentParser(description=__doc__)
    s = p.add_subparsers(dest='command', required=True)
    s.add_parser('name-label', help='label artifacts from the checked-out Git commit subject')
    c = s.add_parser('collect', help='download completed Actions runs through gh')
    c.add_argument('--repo', required=True); c.add_argument('--run', type=int, action='append', required=True)
    c.add_argument('--out', type=Path, required=True); c.add_argument('--include-round141', action='store_true')
    a = s.add_parser('pack', help='collect existing local artifact ZIPs (no remote deletion IDs)')
    a.add_argument('--input', type=Path, action='append', required=True); a.add_argument('--out', type=Path, required=True)
    for cmd in (c, a):
        cmd.add_argument('--max-part-mb', type=int, default=150)
    r = s.add_parser('retry-list', help='print comma-separated unfinished problem IDs from one run attempt')
    r.add_argument('--summary', type=Path, required=True); r.add_argument('--run', required=True)
    r.add_argument('--attempt', required=True)
    v = s.add_parser('verify'); v.add_argument('--manifest', type=Path, required=True)
    j = s.add_parser('restore'); j.add_argument('--manifest', type=Path, required=True); j.add_argument('--out', type=Path, required=True)
    for command in ('prune', 'clean-local'):
        q = s.add_parser(command); q.add_argument('--manifest', type=Path, required=True)
        q.add_argument('--execute', action='store_true'); q.add_argument('--sent', action='store_true')
        if command == 'prune':
            q.add_argument('--artifact-id', type=int, action='append', help='Optional subset of verified receipt IDs')
    args = p.parse_args()
    try:
        if args.command == 'name-label':
            commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
            subject = subprocess.check_output(['git', 'show', '-s', '--format=%s', 'HEAD'], encoding='utf-8', errors='replace').strip()
            print(artifact_label(subject, commit))
        elif args.command in ('collect', 'pack'):
            limit = args.max_part_mb * 1_000_000
            if not 1 <= args.max_part_mb <= 150:
                raise ValueError('max-part-mb must be between 1 and 150')
            if args.command == 'collect':
                manifest = collect(args.repo, args.run, args.out, limit=limit, include_round141=args.include_round141)
            else:
                args.out.mkdir(parents=True, exist_ok=False)
                records = [record_artifact(path) for path in args.input]
                manifest = create_bundle(args.out, args.input, records, limit=limit)
            print('Bundle verified. Send bundle.manifest.json, combined-summary.json, and all listed parts:')
            for part in manifest['parts']:
                print(f'  {part["name"]} ({part["bytes"]} bytes)')
        elif args.command == 'retry-list':
            summary = json.loads(args.summary.read_text(encoding='utf-8'))
            matches = [b for b in summary['batches'] if b['run_id'] == args.run and b['run_attempt'] == args.attempt]
            if len(matches) != 1:
                raise ValueError('run attempt missing or ambiguous in summary')
            group = matches[0]
            if group['status'] != 'passed' and not group['planned']:
                raise ValueError('plan missing; inspect workflow before retrying')
            print(','.join(group['retry_problems']))
        elif args.command in ('verify', 'restore'):
            verify_bundle(args.manifest, restore=args.out if args.command == 'restore' else None)
            print('Bundle and embedded artifact checksums verified')
        elif args.command == 'prune':
            prune(args.manifest, execute=args.execute, sent=args.sent, artifact_ids=args.artifact_id)
        else:
            clean_local(args.manifest, execute=args.execute, sent=args.sent)
    except (ValueError, KeyError, OSError, zipfile.BadZipFile, subprocess.SubprocessError) as exc:
        p.error(str(exc))


if __name__ == '__main__':
    main()
