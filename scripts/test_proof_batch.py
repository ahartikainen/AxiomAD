#!/usr/bin/env python3
"""Deterministic infrastructure tests; no GitHub credentials or Lean required."""
import hashlib
import json
from pathlib import Path
import sys
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import proof_batch as batch
import proof_batch_artifacts as artifacts
import proof_batch_collect_run as collector


class BatchTests(unittest.TestCase):
    def test_pilot_dependency_partition_and_selection(self):
        _, problems, order, _ = batch.load_manifest('research/proof-batches/round151-pilot.json')
        selected = batch.closure(problems, ['guarded-two-endpoints'])
        self.assertEqual(selected, {'guarded-two-endpoints', 'guarded-success', 'bind-success'})
        plan = batch.partition(problems, order, set(order), 4)
        self.assertEqual(len(plan), 4)
        self.assertEqual(set(p for s in plan for p in s['problems']), set(order))
        for shard in plan:
            for i, pid in enumerate(shard['problems']):
                self.assertTrue(set(problems[pid].get('depends_on', [])) <= set(shard['problems'][:i]))
        self.assertEqual(batch.partition(problems, order, set(order), 4), plan)

    def test_wave1_native_partition_and_dependencies(self):
        manifest, problems, order, sources = batch.load_manifest('research/proof-batches/l4-wave1.json')
        self.assertEqual(len(problems), 120)
        self.assertEqual(len(sources), 121)
        self.assertEqual(sum(p.get('support') == 'rounded-graph' for p in problems.values()), 46)
        shards = batch.partition(problems, order, set(order), 16)
        self.assertEqual(len(shards), 16)
        self.assertEqual(sorted(pid for shard in shards for pid in shard['problems']), sorted(order))
        for shard in shards:
            self.assertEqual(shard['needs_native'], any(problems[pid].get('support') for pid in shard['problems']))
            for i, pid in enumerate(shard['problems']):
                self.assertTrue(set(problems[pid]['depends_on']) <= set(shard['problems'][:i]))
        chosen = batch.closure(problems, ['local-dispatch-policy'])
        self.assertTrue({'word-mul-policy', 'parts-unique', 'local-fma-policy'} <= chosen)
        self.assertTrue(all(problems[pid].get('support') == 'rounded-graph' for pid in chosen))

    def test_native_support_profile_fails_closed(self):
        from types import SimpleNamespace
        import time
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            args = SimpleNamespace(mathlib=None, aeneas=None, nightly=None, memory_mib=1024)
            with self.assertRaisesRegex(ValueError, 'requires Mathlib'):
                batch.prepare_support('rounded-graph', root, root, {}, args, time.monotonic()+1)
            # A successful command without a matching lock report must not
            # expose a compiled support path to a candidate.
            args.mathlib = args.aeneas = args.nightly = root
            env = {'LEAN_PATH': 'unchanged'}
            with patch.object(batch, 'run_step', return_value=True):
                with self.assertRaisesRegex(ValueError, 'replay failed'):
                    batch.prepare_support('rounded-graph', root, root, env, args, time.monotonic()+1)
            self.assertEqual(env['LEAN_PATH'], 'unchanged')
            self.assertFalse((root/'support/rounded-graph/completed.json').exists())

    def test_render_preserves_statement_and_indentation(self):
        template = 'theorem t : True := by\n  {{PROOF}}\nend N\n'
        self.assertEqual(batch.render(template, 'first\n| trivial'), 'theorem t : True := by\n  first\n  | trivial\nend N\n')
        with self.assertRaises(ValueError):
            batch.render(template + '{{PROOF}}', 'trivial')

    def test_invalid_manifest_cycle_and_path(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            c = {'id': 'check', 'kind': 'command', 'depends_on': ['check'], 'candidates': [{'id': 'c', 'steps': [['python', '-V']]}], 'verify_steps': [['python', '-V']]}
            batch.write_json(root / 'm.json', {'schema_version': 1, 'batch_id': 'example', 'problems': [c]})
            with self.assertRaisesRegex(ValueError, 'cyclic'):
                batch.load_manifest('m.json', root)
            with self.assertRaises(ValueError):
                batch.inside(root, '../elsewhere')

    def test_failed_and_timed_out_steps_recorded(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            records = []
            def record(r):
                records.append(dict(r))
            self.assertFalse(batch.run_step([sys.executable, '-c', 'raise SystemExit(4)'], path, None, path / 'failed.log', 5, record))
            self.assertEqual(records[-1]['returncode'], 4)
            self.assertFalse(batch.run_step([sys.executable, '-c', 'import time; time.sleep(10)'], path, None, path / 'timeout.log', 0.1, record))
            self.assertEqual(records[-1]['status'], 'timeout')
            self.assertEqual(records[-1]['log_sha256'], batch.file_sha(path / 'timeout.log'))

    def test_json_gate_rejects_partial_result(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            batch.write_json(root / 'report.json', {'result': {'status': 'incomplete'}})
            p = {'require_json': [{'root': 'scratch', 'path': 'report.json', 'key': ['result', 'status'], 'equals': 'passed'}]}
            with self.assertRaisesRegex(ValueError, 'gate failed'):
                batch.check_json_gates(p, root, root, root)


def make_artifact(path, *, run=100, attempt=1, shard=0, expected=2, marker=True, status='passed', pad=0):
    pid = 'p' + str(shard)
    plan = {'batch_id': 'batch', 'commit': 'abc', 'shards': [{'index': i, 'problems': ['p' + str(i)]} for i in range(expected)]}
    summary = {'batch_id': 'batch', 'commit': 'abc', 'run_id': str(run), 'run_attempt': str(attempt),
               'shard': shard, 'shards': expected, 'status': status,
               'problems': {pid: {'status': 'proved' if status == 'passed' else 'failed', 'attempts': [{'id': 'a'}]}}}
    raw = json.dumps(summary).encode()
    with zipfile.ZipFile(path, 'x', compression=zipfile.ZIP_STORED) as z:
        z.writestr('plan.json', json.dumps(plan))
        z.writestr('results/summary.json', raw)
        if marker:
            m = {k: summary[k] for k in ('batch_id', 'commit', 'run_id', 'run_attempt', 'shard')}
            z.writestr('results/completed.json', json.dumps({**m, 'status': 'passed', 'summary_sha256': hashlib.sha256(raw).hexdigest()}))
        if pad:
            z.writestr('results/diagnostics.log', b'a' * pad)


def metadata(path, aid=11, run=100, attempt=1, shard=0):
    return {'id': aid, 'name': f'axiomad-proof-batch-{run}-{attempt}-s{shard}', 'expired': False,
            'workflow_run': {'id': run}, 'digest': 'sha256:' + batch.file_sha(path),
            'size_in_bytes': path.stat().st_size, 'created_at': '2026-12-10T00:00:00Z'}


class ArtifactTests(unittest.TestCase):
    def test_split_reassemble_and_detect_damage(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp); path = root / 'first.zip'; out = root / 'bundle'; out.mkdir()
            make_artifact(path, expected=1, pad=10000)
            manifest = artifacts.create_bundle(out, [path], [artifacts.record_artifact(path)], limit=1024)
            self.assertGreater(len(manifest['parts']), 1)
            self.assertTrue(all(p['bytes'] <= 1024 for p in manifest['parts']))
            self.assertFalse((out / 'proof-batches.zip').exists())
            mp = out / 'bundle.manifest.json'
            restored = root / 'restored.zip'
            artifacts.verify_bundle(mp, restore=restored)
            self.assertEqual(batch.file_sha(restored), manifest['archive']['sha256'])
            with self.assertRaises(FileExistsError):
                artifacts.verify_bundle(mp, restore=restored)
            self.assertTrue(restored.exists())
            part = out / manifest['parts'][0]['name']; data = part.read_bytes(); part.write_bytes(bytes([data[0] ^ 1]) + data[1:])
            with self.assertRaisesRegex(ValueError, 'checksum mismatch'):
                artifacts.verify_bundle(mp)

    def test_missing_shards_and_rerun_not_merged(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp); a = root / 'a.zip'; b = root / 'b.zip'; c = root / 'c.zip'
            make_artifact(a, shard=0); make_artifact(b, shard=1); make_artifact(c, shard=0, attempt=2)
            rows = [artifacts.record_artifact(p) for p in (a, b, c)]
            summary = artifacts.aggregate(rows)
            self.assertEqual([g['status'] for g in summary['batches']], ['passed', 'incomplete'])
            self.assertEqual(summary['batches'][1]['missing_shards'], [1])
            self.assertEqual(summary['batches'][0]['retry_problems'], [])
            self.assertEqual(summary['batches'][1]['retry_problems'], ['p1'])

    def test_invalid_completion_marker_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp) / 'bad.zip'; make_artifact(p, status='incomplete', marker=True)
            with self.assertRaisesRegex(ValueError, 'completion marker'):
                artifacts.inspect_artifact(p)

    def test_dry_run_verified_remote_cleanup_and_changed_metadata(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp); p = root / 'a.zip'; out = root / 'bundle'; out.mkdir()
            make_artifact(p, expected=1); m = metadata(p)
            row = artifacts.record_artifact(p, repo='owner/repo', metadata=m, run=100)
            artifacts.create_bundle(out, [p], [row]); mp = out / 'bundle.manifest.json'
            with patch.object(artifacts, 'gh_json') as gh, patch.object(artifacts.subprocess, 'run') as command:
                artifacts.prune(mp)
                gh.assert_not_called(); command.assert_not_called()
                with self.assertRaisesRegex(ValueError, 'requires --sent'):
                    artifacts.prune(mp, execute=True)
                gh.return_value = {**m, 'digest': 'sha256:wrong'}
                with self.assertRaisesRegex(ValueError, 'metadata changed'):
                    artifacts.prune(mp, execute=True, sent=True)
                command.assert_not_called()
                gh.return_value = m
                artifacts.prune(mp, execute=True, sent=True)
                command.assert_called_once_with(['gh', 'api', '--method', 'DELETE', 'repos/owner/repo/actions/artifacts/11'], check=True)
            self.assertTrue((out / 'proof-batches.zip').is_file())
            artifacts.clean_local(mp)
            self.assertTrue((out / 'proof-batches.zip').is_file())
            artifacts.clean_local(mp, execute=True, sent=True)
            self.assertFalse((out / 'proof-batches.zip').exists())
            self.assertTrue(mp.exists())

    def test_mock_multi_run_collection_and_remote_digest(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp); a = root / 'a.zip'; b = root / 'b.zip'; out = root / 'download'
            make_artifact(a, run=100, expected=1); make_artifact(b, run=200, expected=1)
            md = {100: metadata(a, aid=11), 200: metadata(b, aid=12, run=200)}
            def api(endpoint, *, paginate=False):
                run = int(endpoint.split('/runs/')[1].split('/')[0])
                return [{'artifacts': [md[run]]}] if paginate else {'id': run, 'status': 'completed', 'conclusion': 'success'}
            def download(repo, aid, path):
                path.write_bytes((a if aid == 11 else b).read_bytes())
            with patch.object(artifacts, 'gh_json', side_effect=api), patch.object(artifacts, 'gh_download', side_effect=download):
                manifest = artifacts.collect('owner/repo', [100, 200], out, limit=150_000_000)
            self.assertEqual({r['artifact_id'] for r in manifest['receipt']['artifacts']}, {11, 12})
            self.assertEqual([b['status'] for b in json.loads((out / 'combined-summary.json').read_text())['batches']], ['passed', 'passed'])
            bad = {**md[100], 'digest': 'sha256:wrong'}
            with self.assertRaisesRegex(ValueError, 'digest mismatch'):
                artifacts.record_artifact(a, repo='owner/repo', metadata=bad, run=100)


class CollectorTests(unittest.TestCase):
    def make_case(self, root, *, missing=False, setup_failed=False):
        plan = {'batch_id': 'batch', 'commit': 'abc', 'shards': [{'index': i, 'problems': ['p' + str(i)]} for i in range(2)]}
        # Old shard artifacts need not include selected; real plans always do.
        plan['selected'] = ['p0', 'p1']
        plan_path = root / 'plan.json'
        batch.write_json(plan_path, plan)
        paths, md = {}, []
        for shard in range(1 if missing else 2):
            path = root / f'{shard}.zip'
            if setup_failed and shard == 1:
                with zipfile.ZipFile(path, 'x') as z:
                    z.writestr('workflow-status.json', json.dumps({'run_id': '100', 'run_attempt': '1', 'commit': 'abc', 'shard': 1, 'batch_status': 'setup_failed_or_not_run'}))
            else:
                # Preserve a failed proof shard as well as a successful shard.
                make_artifact(path, shard=shard, marker=shard == 0, status='passed' if shard == 0 else 'incomplete')
                # Add the exact plan and a measured attempt to the fixture.
                with zipfile.ZipFile(path) as old:
                    data = {n: old.read(n) for n in old.namelist()}
                data['plan.json'] = json.dumps(plan).encode()
                summary = json.loads(data['results/summary.json'])
                summary['elapsed_seconds'] = 1.25
                problem = summary['problems'][f'p{shard}']
                problem['elapsed_seconds'] = 0.75
                problem['attempts'][0].update(elapsed_seconds=0.5, steps=[{'seconds': 0.25}])
                data['results/summary.json'] = json.dumps(summary).encode()
                if 'results/completed.json' in data:
                    marker = json.loads(data['results/completed.json'])
                    marker['summary_sha256'] = hashlib.sha256(data['results/summary.json']).hexdigest()
                    data['results/completed.json'] = json.dumps(marker).encode()
                with zipfile.ZipFile(path, 'w') as z:
                    for n, b in data.items():
                        z.writestr(n, b)
            paths[11+shard] = path
            md.append(metadata(path, aid=11+shard, shard=shard))
        # A second attempt and another run may both be present in API results;
        # neither is a cleanup target for this attempt.
        md.extend([metadata(paths[11], aid=99, attempt=2), metadata(paths[11], aid=98, run=200)])
        out = root / 'collected'
        info = {'id': 100, 'run_attempt': 1, 'head_sha': 'abc', 'status': 'in_progress', 'run_started_at': '2026-12-10T00:00:00Z'}
        jobs = [{'id': 1001, 'run_id': 100, 'name': 'Solve shard 0', 'status': 'completed', 'conclusion': 'success',
                 'started_at': '2026-12-10T00:00:02Z', 'completed_at': '2026-12-10T00:00:12Z',
                 'steps': [{'name': 'proof', 'started_at': '2026-12-10T00:00:05Z', 'completed_at': '2026-12-10T00:00:08Z'}]}]
        def api(endpoint, *, paginate=False):
            if endpoint.endswith('/attempts/1'):
                return info
            if '/jobs?' in endpoint:
                return [{'jobs': jobs}]
            if '/artifacts?' in endpoint:
                return [{'artifacts': md}]
            return next(m for m in md if m['id'] == int(endpoint.rsplit('/', 1)[-1]))
        def download(repo, aid, path):
            path.write_bytes(paths[aid].read_bytes())
        with patch.object(artifacts, 'gh_json', side_effect=api), patch.object(artifacts, 'gh_download', side_effect=download):
            collection = collector.collect_run('owner/repo', 100, 1, plan_path, out, limit=1024)
        # Simulate the uploaded, downloadable outer ZIP.
        uploaded = root / 'published.zip'
        with zipfile.ZipFile(uploaded, 'x', compression=zipfile.ZIP_STORED) as z:
            for f in out.iterdir():
                z.write(f, f.name)
        paths[80] = uploaded
        md.append({**metadata(uploaded, aid=80), 'name': 'axiomad-proof-batch-100-1-combined'})
        return out, collection, uploaded, api, download

    def test_collection_timing_and_complete_failed_proof_cleanup(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out, collection, uploaded, api, download = self.make_case(root)
            self.assertTrue(collection['all_shards_collected'])
            self.assertEqual(collection['proof_batch_status'], 'incomplete')
            self.assertEqual(collection['counts']['failed'], 1)
            self.assertGreater(len(json.loads((out/'bundle.manifest.json').read_text())['parts']), 1)
            timing = json.loads((out/'workflow-timing.json').read_text())
            self.assertEqual(timing['solve_runner_seconds'], 10)
            self.assertEqual(timing['run_start_to_last_solve_seconds'], 12)
            self.assertIn('0.75,0.5,0.25', (out/'problem-timing.csv').read_text())
            # Both successful and unsuccessful proof evidence are retained.
            row = artifacts.record_artifact(uploaded, repo='owner/repo', metadata=api('artifacts/80'), run=100)
            raw = artifacts.record_artifact(root/'0.zip')
            summary = artifacts.aggregate([raw, row])
            self.assertEqual(len(summary['batches']), 1)
            self.assertEqual(summary['batches'][0]['counts']['proved'], 1)
            self.assertEqual(summary['batches'][0]['retry_problems'], ['p1'])
            with patch.object(artifacts, 'gh_json', side_effect=api), patch.object(artifacts, 'gh_download', side_effect=download), patch.object(artifacts.subprocess, 'run') as command:
                self.assertTrue(collector.finalize('owner/repo', 100, 1, out, 80, batch.file_sha(uploaded), delete_shards=True, ledger=root/'ledger.json'))
                self.assertEqual([c.args[0][-1] for c in command.call_args_list], ['repos/owner/repo/actions/artifacts/11', 'repos/owner/repo/actions/artifacts/12'])
            # Local pack/collect/prune sees the outer identity, not deleted inner IDs.
            local = root / 'local'; local.mkdir()
            manifest = artifacts.create_bundle(local, [uploaded], [row])
            self.assertEqual([r['artifact_id'] for r in manifest['receipt']['artifacts']], [80])

    def test_partial_collection_never_deletes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out, c, uploaded, api, download = self.make_case(root, missing=True)
            self.assertFalse(c['all_shards_collected'])
            self.assertEqual(c['missing_shards'], [1])
            with patch.object(artifacts, 'gh_json', side_effect=api), patch.object(artifacts, 'gh_download', side_effect=download), patch.object(artifacts.subprocess, 'run') as command:
                self.assertFalse(collector.finalize('owner/repo', 100, 1, out, 80, '', delete_shards=True, ledger=root/'ledger.json'))
                command.assert_not_called()

    def test_setup_failure_with_no_shard_plan_retained(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out, c, uploaded, api, download = self.make_case(root, setup_failed=True)
            self.assertTrue(c['all_shards_collected'])
            row = artifacts.record_artifact(uploaded)
            g = artifacts.aggregate([row])['batches'][0]
            self.assertEqual(g['retry_problems'], ['p1'])
            self.assertIn('not_observed', (out/'problem-timing.csv').read_text())

    def test_cleanup_disabled_and_corrupt_publication_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out, c, uploaded, api, download = self.make_case(root)
            with patch.object(artifacts, 'gh_json', side_effect=api), patch.object(artifacts, 'gh_download', side_effect=download), patch.object(artifacts.subprocess, 'run') as command:
                self.assertFalse(collector.finalize('owner/repo', 100, 1, out, 80, '', delete_shards=False, ledger=root/'ledger.json'))
                with self.assertRaisesRegex(ValueError, 'digest/size mismatch'):
                    collector.finalize('owner/repo', 100, 1, out, 80, 'wrong', delete_shards=True, ledger=root/'ledger.json')
                # Uploaded bytes are self-consistent but differ from verified local files.
                (out/'problem-timing.csv').write_text('tampered')
                with self.assertRaisesRegex(ValueError, 'file differs'):
                    collector.finalize('owner/repo', 100, 1, out, 80, '', delete_shards=True, ledger=root/'ledger.json')
                command.assert_not_called()

    def test_published_artifact_delayed_visibility_and_partial_download(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out, _, uploaded, api, download = self.make_case(root)
            attempts = {'metadata': 0, 'download': 0}
            def delayed_api(endpoint, **kwargs):
                if endpoint.endswith('/artifacts/80'):
                    attempts['metadata'] += 1
                    if attempts['metadata'] == 1:
                        raise subprocess.CalledProcessError(1, ['gh', 'api'])
                return api(endpoint, **kwargs)
            def delayed_download(repo, aid, path):
                attempts['download'] += 1
                self.assertFalse(path.exists())
                if attempts['download'] <= 2:
                    path.write_bytes(b'partial HTTP response')
                    raise subprocess.CalledProcessError(1, ['gh', 'api'])
                download(repo, aid, path)
            with patch.object(artifacts, 'gh_json', side_effect=delayed_api), \
                    patch.object(artifacts, 'gh_download', side_effect=delayed_download), \
                    patch.object(collector.time, 'sleep') as sleep, \
                    patch.object(artifacts.subprocess, 'run') as command:
                self.assertTrue(collector.finalize('owner/repo', 100, 1, out, 80, batch.file_sha(uploaded), delete_shards=True, ledger=root/'ledger.json'))
                self.assertEqual(attempts, {'metadata': 2, 'download': 3})
                self.assertEqual([c.args[0] for c in sleep.call_args_list], [1, 1, 2])
                self.assertEqual(command.call_count, 2)

    def test_published_artifact_retry_exhausted_never_deletes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out, _, uploaded, api, _ = self.make_case(root)
            with patch.object(artifacts, 'gh_json', side_effect=api), \
                    patch.object(artifacts, 'gh_download', side_effect=subprocess.CalledProcessError(1, ['gh', 'api'])) as download, \
                    patch.object(collector.time, 'sleep') as sleep, \
                    patch.object(artifacts.subprocess, 'run') as command:
                with self.assertRaises(subprocess.CalledProcessError):
                    collector.finalize('owner/repo', 100, 1, out, 80, batch.file_sha(uploaded), delete_shards=True, ledger=root/'ledger.json')
                self.assertEqual(download.call_count, len(collector.PUBLISHED_READ_BACKOFF) + 1)
                self.assertEqual(sleep.call_count, len(collector.PUBLISHED_READ_BACKOFF))
                command.assert_not_called()
                self.assertFalse((root/'ledger.json').exists())

    def test_current_pointer_and_32_shards(self):
        pointer = (batch.ROOT / batch.CURRENT).read_text().strip()
        self.assertTrue(pointer.endswith('.json'))
        batch.load_manifest(pointer)
        _, ps, order, _ = batch.load_manifest('research/proof-batches/l4-wave1.json')
        groups = batch.partition(ps, order, set(order), 32)
        self.assertEqual(len(groups), 32)
        self.assertEqual(max(len(g['problems']) for g in groups), 46)
        self.assertEqual(sum(len(g['problems']) for g in groups), 120)


if __name__ == '__main__':
    unittest.main()
