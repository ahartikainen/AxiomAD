#!/usr/bin/env python3
"""Collect one Actions attempt after its matrix finishes; prune only after upload verification.

The collector never executes candidate code, never combines different attempts,
and never changes the proof registry. Its write token is scoped to the collector
job, not the proof runners. A partial collection cannot authorize deletion.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time
import zipfile

import proof_batch_artifacts as artifacts
from proof_batch import file_sha, now, write_json


def current_metadata(repo, run, attempt):
    info = artifacts.gh_json(f'repos/{repo}/actions/runs/{run}/attempts/{attempt}')
    if int(info['id']) != run or int(info['run_attempt']) != attempt:
        raise ValueError('workflow run attempt identity mismatch')
    return info


def timing_report(repo, run, attempt, info):
    pages = artifacts.gh_json(f'repos/{repo}/actions/runs/{run}/attempts/{attempt}/jobs?per_page=100', paginate=True)
    def timings(row):
        return {k: row.get(k) for k in ('name', 'status', 'conclusion', 'started_at', 'completed_at')} | {
            'elapsed_seconds': artifacts.elapsed_seconds(row.get('started_at'), row.get('completed_at'))}
    jobs = []
    for page in pages:
        for job in page['jobs']:
            if int(job['run_id']) != run:
                raise ValueError('job timing belongs to another run')
            jobs.append(timings(job) | {'job_id': job['id'], 'steps': [timings(s) for s in job.get('steps', [])]})
    solve = [j for j in jobs if j['name'].startswith('Solve shard ')]
    starts = [j['started_at'] for j in solve if j['started_at']]
    ends = [j['completed_at'] for j in solve if j['completed_at']]
    start = min(starts) if starts else None
    end = max(ends) if ends else None
    completed = all(j['elapsed_seconds'] is not None for j in solve) and bool(solve)
    return {'run_id': run, 'run_attempt': attempt, 'captured_at': now(),
            'run_started_at': info.get('run_started_at'), 'solve_jobs_observed': len(solve),
            'all_observed_solve_timings_complete': completed,
            'solve_runner_seconds': round(sum(j['elapsed_seconds'] or 0 for j in solve), 3),
            'solve_wall_seconds': artifacts.elapsed_seconds(start, end) if completed else None,
            'run_start_to_last_solve_seconds': artifacts.elapsed_seconds(info.get('run_started_at'), end) if completed else None,
            'jobs': jobs, 'note': 'Snapshot after solve jobs; collector completion and final upload are not yet observable.'}


def collect_run(repo, run, attempt, plan_path, out, *, limit=150_000_000, name_prefix=None):
    started = time.monotonic()
    artifacts.require_repo(repo)
    plan_path = Path(plan_path)
    plan = json.loads(plan_path.read_text(encoding='utf-8'))
    info = current_metadata(repo, run, attempt)
    if info['head_sha'] != plan['commit']:
        raise ValueError('workflow run commit differs from plan')
    name_prefix = artifacts.require_artifact_prefix(name_prefix, plan['commit'], run, attempt)
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=False)
    expected = set(range(len(plan['shards'])))
    matches = {}
    for page in artifacts.gh_json(f'repos/{repo}/actions/runs/{run}/artifacts?per_page=100', paginate=True):
        for a in page['artifacts']:
            parsed = artifacts.BATCH_NAME.fullmatch(a['name'])
            if parsed is None or (int(parsed[1]), int(parsed[2])) != (run, attempt):
                continue
            shard = int(parsed[3])
            if (a['name'] != f'{name_prefix}-s{shard}' or shard not in expected
                    or shard in matches or a['expired']):
                raise ValueError('unexpected, duplicate or expired shard artifact: ' + a['name'])
            matches[shard] = a
    records, paths = [], []
    with tempfile.TemporaryDirectory(prefix='axiomad-collect-') as tmp:
        for shard, a in sorted(matches.items()):
            path = Path(tmp) / f'{a["id"]}.zip'
            artifacts.gh_download(repo, int(a['id']), path)
            row = artifacts.record_artifact(path, repo=repo, metadata=a, run=run)
            details = row['inspection']
            status = details.get('summary') or details.get('workflow_status') or {}
            if (details['kind'] != 'proof-batch' or status.get('commit') != plan['commit']
                    or details.get('plan') not in (None, plan)):
                raise ValueError('shard artifact commit or plan mismatch')
            # Setup failure may occur before the shard writes its own plan.
            # The separately reproduced run plan still describes its obligations.
            details['plan'] = plan
            records.append(row)
            paths.append(path)
            print(f'Collected shard {shard}: {path.stat().st_size} bytes', flush=True)
        if not records:
            raise ValueError('no shard evidence uploaded in this attempt; no artifacts will be deleted')
        artifacts.create_bundle(out, paths, records, limit=limit, run_info=[{
            k: info.get(k) for k in ('id', 'run_attempt', 'head_sha', 'status', 'conclusion', 'html_url')}])
    (out / 'plan.json').write_bytes(plan_path.read_bytes())
    summary = json.loads((out / 'combined-summary.json').read_text(encoding='utf-8'))
    if len(summary['batches']) != 1:
        raise ValueError('shard summaries do not describe one batch attempt')
    group = summary['batches'][0]
    # Use known plan assignment even for missing shards, not just observed problems.
    assignment = {pid: s['index'] for s in plan['shards'] for pid in s['problems']}
    with (out / 'problem-timing.csv').open('w', newline='', encoding='utf-8') as f:
        fields = ['problem', 'shard', 'status', 'winner', 'attempts', 'elapsed_seconds', 'attempt_seconds', 'command_seconds']
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        for pid in plan['selected']:
            p = group['problems'].get(pid, {'status': 'not_observed'})
            w.writerow({'problem': pid, 'shard': assignment[pid]} | {k: p.get(k) for k in fields[2:]})
    # Timing API failure must not discard the proof evidence. Record the gap.
    try:
        timing = timing_report(repo, run, attempt, info)
        timing['expected_solve_jobs'] = len(expected)
        timing['all_expected_solve_timings_complete'] = (timing['all_observed_solve_timings_complete'] and timing['solve_jobs_observed'] == len(expected))
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        timing = {'run_id': run, 'run_attempt': attempt, 'timing_api_error': str(exc)}
    timing['collection_seconds_before_upload'] = round(time.monotonic() - started, 3)
    write_json(out / 'workflow-timing.json', timing)
    collection = {'schema_version': 1, 'repository': repo, 'run_id': run, 'run_attempt': attempt,
                  'commit': plan['commit'], 'batch_id': plan['batch_id'], 'plan_sha256': file_sha(plan_path),
                  'artifact_prefix': name_prefix,
                  'expected_shards': sorted(expected), 'collected_shards': sorted(matches),
                  'missing_shards': sorted(expected - matches.keys()), 'all_shards_collected': set(matches) == expected,
                  'proof_batch_status': group['status'], 'counts': group['counts'], 'created_at': now()}
    write_json(out / 'collection.json', collection)
    print(json.dumps(collection, indent=2), flush=True)
    return collection


# The artifact service can finalize an upload before the REST download is
# visible. Retry only read operations, never identity or digest failures, and
# never deletion. The bounded delay also handles transient network failures.
PUBLISHED_READ_BACKOFF = (1, 2, 4, 8, 16, 30, 30)


def retry_published_read(operation, description):
    for delay in (*PUBLISHED_READ_BACKOFF, None):
        try:
            return operation()
        except subprocess.CalledProcessError as exc:
            if delay is None:
                raise
            print(f'{description} failed (exit {exc.returncode}); retrying in {delay}s', flush=True)
            time.sleep(delay)


def verify_published_bundle(repo, run, attempt, out, artifact_id, upload_digest):
    """Check actual downloadable replacement, not just the upload step status."""
    out = Path(out).resolve()
    collection = json.loads((out / 'collection.json').read_text(encoding='utf-8'))
    prefix = artifacts.require_artifact_prefix(collection.get('artifact_prefix'), collection['commit'], run, attempt)
    # Accept the legacy name when checking an older published bundle.
    expected_names = {f'zip-{prefix}-combined', f'{prefix}-combined'}
    if (collection['repository'], collection['run_id'], collection['run_attempt']) != (repo, run, attempt):
        raise ValueError('local collection identity mismatch')
    receipt = artifacts.verify_bundle(out / 'bundle.manifest.json')
    metadata = retry_published_read(
        lambda: artifacts.gh_json(f'repos/{repo}/actions/artifacts/{artifact_id}'),
        'Published artifact metadata retrieval')
    if (metadata['id'] != artifact_id or metadata['name'] not in expected_names or metadata['expired']
            or (metadata.get('workflow_run') or {}).get('id') != run):
        raise ValueError('uploaded bundle identity mismatch')
    with tempfile.TemporaryDirectory(prefix='axiomad-published-') as tmp:
        path = Path(tmp) / 'published.zip'
        def download():
            # gh_download opens exclusively; a failed request may leave a
            # partial or empty file. Never verify that file as a replacement.
            path.unlink(missing_ok=True)
            artifacts.gh_download(repo, artifact_id, path)
        retry_published_read(download, 'Published artifact ZIP retrieval')
        digest = file_sha(path)
        if (metadata['size_in_bytes'] != path.stat().st_size
                or (metadata.get('digest') and metadata['digest'] != 'sha256:' + digest)
                or (upload_digest and upload_digest.removeprefix('sha256:') != digest)):
            raise ValueError('uploaded bundle digest/size mismatch')
        with zipfile.ZipFile(path) as z:
            files = {f.name: f for f in out.iterdir() if f.is_file()}
            entries = [i.filename for i in z.infolist() if not i.is_dir()]
            if len(entries) != len(set(entries)) or set(entries) != set(files):
                raise ValueError('uploaded bundle file set differs')
            for name, local in files.items():
                with z.open(name) as src:
                    if z.getinfo(name).file_size != local.stat().st_size or hashlib.file_digest(src, 'sha256').hexdigest() != file_sha(local):
                        raise ValueError('uploaded bundle file differs: ' + name)
            # Reopen the nested archive, check each raw shard and coverage.
            artifacts.inspect_combined(z)
    return collection, receipt


def finalize(repo, run, attempt, out, artifact_id, upload_digest, *, delete_shards, ledger):
    collection, receipt = verify_published_bundle(repo, run, attempt, out, artifact_id, upload_digest)
    if not delete_shards or not collection['all_shards_collected']:
        print('Published bundle verified. Keeping individual shards (disabled or incomplete collection).', flush=True)
        return False
    rows = receipt['artifacts']
    prefix = artifacts.require_artifact_prefix(collection.get('artifact_prefix'), collection['commit'], run, attempt)
    expected = {f'{prefix}-s{i}' for i in collection['expected_shards']}
    if (len(rows) != len(expected) or {r['name'] for r in rows} != expected
            or any(r.get('repository') != repo or r.get('run_id') != run or r.get('run_attempt') != attempt
                   or r.get('artifact_id') == artifact_id for r in rows)):
        raise ValueError('receipt is not exactly the current attempt shard set')
    artifacts.delete_verified_records(rows, Path(ledger))
    print(f'Published replacement verified. Deleted {len(rows)} exact shard artifact IDs.', flush=True)
    return True


def main():
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(dest='command', required=True)
    c = commands.add_parser('collect')
    c.add_argument('--plan', required=True, type=Path)
    c.add_argument('--name-prefix', help='exact artifact prefix emitted by the plan job')
    f = commands.add_parser('finalize')
    f.add_argument('--artifact-id', required=True, type=int)
    f.add_argument('--upload-digest', default='')
    f.add_argument('--delete-shards', action='store_true')
    f.add_argument('--ledger', required=True, type=Path)
    for cmd in (c, f):
        cmd.add_argument('--repo', required=True)
        cmd.add_argument('--run', required=True, type=int)
        cmd.add_argument('--attempt', required=True, type=int)
        cmd.add_argument('--out', required=True, type=Path)
    args = p.parse_args()
    try:
        if args.command == 'collect':
            collect_run(args.repo, args.run, args.attempt, args.plan, args.out, name_prefix=args.name_prefix)
        else:
            finalize(args.repo, args.run, args.attempt, args.out, args.artifact_id, args.upload_digest,
                     delete_shards=args.delete_shards, ledger=args.ledger)
    except (OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile, subprocess.SubprocessError) as exc:
        p.error(str(exc))


if __name__ == '__main__':
    main()
