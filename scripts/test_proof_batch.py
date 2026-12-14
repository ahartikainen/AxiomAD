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
import proof_batch_resume as resume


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


def make_artifact(path, *, run=100, attempt=1, shard=0, expected=2, marker=True, status='passed', pad=0, commit='abc'):
    pid = 'p' + str(shard)
    plan = {'batch_id': 'batch', 'commit': commit, 'shards': [{'index': i, 'problems': ['p' + str(i)]} for i in range(expected)]}
    summary = {'batch_id': 'batch', 'commit': commit, 'run_id': str(run), 'run_attempt': str(attempt),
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
    def test_commit_label_sanitization_and_run_isolation(self):
        commit = '0123456789abcdef' * 2 + '01234567'
        self.assertEqual(artifacts.artifact_label('Fix: L4 / \u00c4\u00e4 & \u03bb / <test> \n', commit), 'axiomad-proof-batch-fix-l4-aa-test--0123456789ab')
        self.assertEqual(artifacts.artifact_label('!!!', commit), 'axiomad-proof-batch-commit--0123456789ab')
        prefix = artifacts.artifact_prefix('A' * 100, commit, 100, 1)
        self.assertIn('a' * 64 + '--', prefix)
        self.assertEqual(artifacts.BATCH_NAME.fullmatch(prefix + '-s3').groups(), ('100', '1', '3'))
        self.assertEqual(artifacts.COMBINED_NAME.fullmatch(prefix + '-combined').groups(), ('100', '1'))
        self.assertNotEqual(prefix, artifacts.artifact_prefix('A'*100, commit, 100, 2))
        self.assertNotEqual(prefix, artifacts.artifact_prefix('A'*100, commit, 101, 1))
        self.assertEqual(artifacts.require_artifact_prefix(prefix, commit, 100, 1), prefix)
        with self.assertRaises(ValueError):
            artifacts.require_artifact_prefix(prefix, commit, 100, 2)
        self.assertEqual(artifacts.require_artifact_prefix(None, commit, 100, 2), 'axiomad-proof-batch-100-2')

    def test_combined_zip_prefix_is_outer_only(self):
        commit = 'a' * 40
        prefix = artifacts.artifact_prefix('Fix layout', commit, 100, 1)
        for p in (prefix, 'axiomad-proof-batch-100-1'):
            for marker in ('', 'zip-'):
                self.assertEqual(artifacts.COMBINED_NAME.fullmatch(marker + p + '-combined').groups(), ('100', '1'))
            self.assertIsNone(artifacts.BATCH_NAME.fullmatch('zip-' + p + '-s0'))
            self.assertIsNone(artifacts.COMBINED_NAME.fullmatch('zip-zip-' + p + '-combined'))
            with self.assertRaises(ValueError):
                artifacts.require_artifact_prefix('zip-' + p, commit, 100, 1)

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
    def make_case(self, root, *, missing=False, setup_failed=False, named=False, legacy_combined=False):
        commit = "a" * 40 if named else "abc"
        prefix = artifacts.artifact_prefix("Fix: L4 / proof bank", commit, 100, 1) if named else "axiomad-proof-batch-100-1"
        plan = {'batch_id': 'batch', 'commit': commit, 'shards': [{'index': i, 'problems': ['p' + str(i)]} for i in range(2)]}
        # Old shard artifacts need not include selected; real plans always do.
        plan['selected'] = ['p0', 'p1']
        plan_path = root / 'plan.json'
        batch.write_json(plan_path, plan)
        paths, md = {}, []
        for shard in range(1 if missing else 2):
            path = root / f'{shard}.zip'
            if setup_failed and shard == 1:
                with zipfile.ZipFile(path, 'x') as z:
                    z.writestr('workflow-status.json', json.dumps({'run_id': '100', 'run_attempt': '1', 'commit': commit, 'shard': 1, 'batch_status': 'setup_failed_or_not_run'}))
            else:
                # Preserve a failed proof shard as well as a successful shard.
                make_artifact(path, shard=shard, marker=shard == 0, status='passed' if shard == 0 else 'incomplete', commit=commit)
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
            md.append({**metadata(path, aid=11+shard, shard=shard), "name": f"{prefix}-s{shard}"})
        # A second attempt and another run may both be present in API results;
        # neither is a cleanup target for this attempt.
        md.extend([metadata(paths[11], aid=99, attempt=2), metadata(paths[11], aid=98, run=200)])
        out = root / 'collected'
        info = {'id': 100, 'run_attempt': 1, 'head_sha': commit, 'status': 'in_progress', 'run_started_at': '2026-12-10T00:00:00Z'}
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
            collection = collector.collect_run('owner/repo', 100, 1, plan_path, out, limit=1024, name_prefix=prefix if named else None)
        # Simulate the uploaded, downloadable outer ZIP.
        uploaded = root / 'published.zip'
        with zipfile.ZipFile(uploaded, 'x', compression=zipfile.ZIP_STORED) as z:
            for f in out.iterdir():
                z.write(f, f.name)
        paths[80] = uploaded
        combined_name = f'{prefix}-combined' if legacy_combined else f'zip-{prefix}-combined'
        md.append({**metadata(uploaded, aid=80), 'name': combined_name})
        return out, collection, uploaded, api, download

    def test_named_collection_and_cleanup(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out, collection, uploaded, api, download = self.make_case(root, named=True)
            prefix = artifacts.artifact_prefix('Fix: L4 / proof bank', 'a' * 40, 100, 1)
            self.assertEqual(collection['artifact_prefix'], prefix)
            md = api('artifacts/80')
            row = artifacts.record_artifact(uploaded, repo='owner/repo', metadata=md, run=100)
            self.assertEqual(row['name'], 'zip-' + prefix + '-combined')
            with self.assertRaisesRegex(ValueError, 'label differs'):
                artifacts.record_artifact(uploaded, repo='owner/repo', metadata={**md, 'name': md['name'].replace('a'*12, 'b'*12)}, run=100)
            with patch.object(artifacts, 'gh_json', side_effect=api), patch.object(artifacts, 'gh_download', side_effect=download), patch.object(artifacts.subprocess, 'run') as command:
                self.assertTrue(collector.finalize('owner/repo', 100, 1, out, 80, batch.file_sha(uploaded), delete_shards=True, ledger=root/'ledger.json'))
                self.assertEqual([c.args[0][-1] for c in command.call_args_list], ['repos/owner/repo/actions/artifacts/11', 'repos/owner/repo/actions/artifacts/12'])

    def test_legacy_named_combined_import_and_publication(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out, collection, uploaded, api, download = self.make_case(root, named=True, legacy_combined=True)
            md = api('artifacts/80')
            self.assertEqual(artifacts.record_artifact(uploaded, repo='owner/repo', metadata=md, run=100)['name'],
                             collection['artifact_prefix'] + '-combined')
            with patch.object(artifacts, 'gh_json', side_effect=api), patch.object(artifacts, 'gh_download', side_effect=download):
                verified, _ = collector.verify_published_bundle('owner/repo', 100, 1, out, 80, batch.file_sha(uploaded))
            self.assertEqual(verified, collection)

    def test_zip_combined_wrong_identity_never_deletes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out, collection, uploaded, api, download = self.make_case(root, named=True)
            md = api('artifacts/80')
            for bad in (md['name'].replace('a'*12, 'b'*12), md['name'].replace('--100-1-', '--100-2-'),
                        'zip-' + md['name'], md['name'].replace('-combined', '-s0')):
                def wrong_api(endpoint, **kwargs):
                    result = api(endpoint, **kwargs)
                    return {**result, 'name': bad} if endpoint.endswith('/artifacts/80') else result
                with self.subTest(name=bad):
                    with self.assertRaises(ValueError):
                        artifacts.record_artifact(uploaded, repo='owner/repo', metadata={**md, 'name': bad}, run=100)
                    with patch.object(artifacts, 'gh_json', side_effect=wrong_api), patch.object(artifacts, 'gh_download', side_effect=download), patch.object(artifacts.subprocess, 'run') as command:
                        with self.assertRaisesRegex(ValueError, 'uploaded bundle identity mismatch'):
                            collector.finalize('owner/repo', 100, 1, out, 80, batch.file_sha(uploaded), delete_shards=True, ledger=root/'ledger.json')
                        command.assert_not_called()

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


class ResumeTests(unittest.TestCase):
    """Synthetic kernel logs exercise evidence binding, not Lean proof validity."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repo = self.root / 'repo'
        self.repo.mkdir()
        batch.git('init', '-q', root=self.repo)
        batch.git('config', 'user.email', 'test@example.invalid', root=self.repo)
        batch.git('config', 'user.name', 'Test', root=self.repo)
        self.directory = self.repo / 'research/proof-batches'
        self.directory.mkdir(parents=True)
        self.manifest_path = 'research/proof-batches/test.json'
        self.manifest = {'schema_version': 1, 'batch_id': 'test', 'problems': []}
        for pid, deps in [('p1', []), ('p2', ['p1']), ('p3', [])]:
            module = 'Test' + pid.upper()
            template = self.directory / (module + '.lean.in')
            template.write_text('theorem ' + pid + ' : True := by\n  {{PROOF}}\n', encoding='utf-8')
            self.manifest['problems'].append({'id': pid, 'module': module, 'theorems': [pid],
                'template': template.relative_to(self.repo).as_posix(), 'depends_on': deps,
                'candidates': [{'id': 'bad', 'tactics': 'fail'}, {'id': 'good', 'tactics': 'trivial'}]})
        (self.repo / 'lean-toolchain').write_text('leanprover/lean4:v4.36.0\n')
        batch.write_json(self.repo / self.manifest_path, self.manifest)
        self.commit()

    def commit(self):
        batch.git('add', '.', root=self.repo)
        batch.git('commit', '-qm', 'test', root=self.repo)

    def artifact(self, name, plan, statuses, *, legacy=False, corrupt=False):
        """Create a minimal historical artifact with exact runner evidence shape."""
        plan = dict(plan)
        if legacy:
            plan.pop('verification_context_sha256', None)
        shard = plan['shards'][0]
        manifest = json.loads((self.repo / plan['manifest']).read_text())
        problems = {p['id']: p for p in manifest['problems']}
        summary = {'batch_id': plan['batch_id'], 'commit': plan['commit'], 'shard': 0, 'shards': 1,
                   'run_id': name, 'run_attempt': '1', 'status': 'incomplete', 'problems': {},
                   'toolchain': {'lean': batch.LEAN_COMMIT, 'mathlib': batch.MATHLIB_REV}}
        path = self.root / (name + '.zip')
        with zipfile.ZipFile(path, 'x') as z:
            def put(name, value):
                z.writestr(name, json.dumps(value, sort_keys=True))
            put('plan.json', plan)
            for f in plan['input_sha256']:
                z.writestr('results/inputs/' + f, (self.repo / f).read_bytes())
            for pid in shard['problems']:
                p = problems[pid]
                base = f'results/problems/{pid}/'
                put(base + 'problem.json', p)
                status = statuses[pid]
                row = {'status': status, 'attempts': []}
                if status == 'proved':
                    c = next(c for c in p['candidates'] if c['id'] == 'good')
                    source = resume.current_source(p, c, self.repo)
                    declaration = {'name': pid, 'kind': 'theorem', 'unsafe': False, 'partial': False,
                                   'references': [], 'proof_references': [], 'levels': [], 'type': ['const', 'True']}
                    log = (f'RESEARCH AUDIT: 1 declarations, 1 theorems, 0 unsafe declarations\n'
                           f'NATIVE DECL: {json.dumps(declaration)}\n'
                           f"'{pid}' does not depend on any axioms\n").encode()
                    audit = batch.audit_log(log.decode(), p['theorems'], p['module'])
                    types = {pid: batch.sha(json.dumps({k: declaration[k] for k in ('levels', 'type')}, sort_keys=True).encode())}
                    winner_path = f'problems/{pid}/002-good'
                    prefix = 'results/' + winner_path + '/'
                    winner = {'status': 'proved', 'id': 'good', 'path': winner_path, 'candidate': c,
                              'source_sha256': batch.sha(source), 'theorem_type_sha256': types, 'axioms': audit['axioms'],
                              'steps': [{'status': 'passed', 'returncode': 0, 'log_sha256': batch.sha(log)}]}
                    row.update(winner='good', winner_path=winner_path, attempts=[winner])
                    put(prefix + 'attempt.json', winner)
                    put(base + 'solution.json', winner)
                    put(prefix + 'kernel-audit.json', audit)
                    z.writestr(prefix + p['module'] + '.lean', source)
                    z.writestr(prefix + 'audited.lean.txt', batch.instrument(source, p['theorems'], native_contracts=True))
                    z.writestr(prefix + 'lean.log', log + (b'changed' if corrupt and pid == 'p1' else b''))
                put(base + 'result.json', row)
                summary['problems'][pid] = row
            put('results/summary.json', summary)
        return path

    def initial(self, **kwargs):
        plan = batch.make_plan(self.manifest_path, shards=1, root=self.repo)
        artifact = self.artifact('initial', plan, {'p1': 'proved', 'p2': 'failed', 'p3': 'proved'}, **kwargs)
        return artifact

    def commit_retry(self, state, retry):
        state_path = 'research/proof-batches/progress.json'
        retry_path = 'research/proof-batches/retry.json'
        retry['resume']['state_path'] = state_path
        batch.write_json(self.repo / state_path, state)
        batch.write_json(self.repo / retry_path, retry)
        self.commit()
        return retry_path

    def test_skip_independent_and_replay_only_winner_then_finish(self):
        state, retry = resume.prepare(self.manifest_path, [self.initial()], root=self.repo)
        self.assertEqual(set(state['solved']), {'p1', 'p3'})
        self.assertEqual(state['unresolved'], ['p2'])
        self.assertEqual(state['replay_prerequisites'], ['p1'])
        self.assertEqual(state['skipped'], ['p3'])
        self.assertEqual(retry['problems'][0]['candidates'], [{'id': 'good', 'tactics': 'trivial'}])
        retry_path = self.commit_retry(state, retry)
        plan = batch.make_plan(retry_path, shards=32, root=self.repo)
        self.assertEqual(plan['selected'], ['p1', 'p2'])
        self.assertEqual(len(plan['shards']), 1)
        second = self.artifact('second', plan, {'p1': 'proved', 'p2': 'proved'})
        final, nothing = resume.prepare(self.manifest_path, [second], previous=state, root=self.repo)
        self.assertIsNone(nothing)
        self.assertEqual(set(final['solved']), {'p1', 'p2', 'p3'})
        self.assertEqual(final['certification'], 'exploratory_only')

    def test_failed_replay_and_changed_dependency_invalidate_dependents(self):
        plan = batch.make_plan(self.manifest_path, root=self.repo)
        first = self.artifact('all', plan, {p: 'proved' for p in plan['selected']})
        state, nothing = resume.prepare(self.manifest_path, [first], root=self.repo)
        self.assertIsNone(nothing)
        plan = batch.make_plan(self.manifest_path, only='p1', root=self.repo)
        fail = self.artifact('failed-replay', plan, {'p1': 'failed'})
        next_state, _ = resume.prepare(self.manifest_path, [fail], previous=state, root=self.repo)
        self.assertEqual(set(next_state['solved']), {'p3'})
        self.assertEqual(set(next_state['unresolved']), {'p1', 'p2'})
        path = self.repo / self.manifest['problems'][0]['template']
        path.write_text(path.read_text() + '\n-- changed statement source\n')
        self.commit()
        changed, _ = resume.prepare(self.manifest_path, [], previous=state, root=self.repo)
        self.assertEqual(set(changed['solved']), {'p3'})

    def test_context_change_rechecks_original_without_reusing_evidence(self):
        first = self.initial()
        state, retry = resume.prepare(self.manifest_path, [first], root=self.repo)
        path = self.commit_retry(state, retry)
        (self.repo / 'lean-toolchain').write_text('different\n')
        self.commit()
        recovered = batch.make_plan(path, root=self.repo)
        self.assertEqual(recovered['manifest'], self.manifest_path)
        self.assertEqual(recovered['selected'], ['p1', 'p3', 'p2'])
        self.assertNotIn('resume', recovered)
        self.assertFalse(recovered['context_recovery']['previous_results_reused'])
        self.assertEqual(recovered['context_recovery']['expected_context_sha256'], state['context_sha256'])
        self.assertEqual(recovered['context_recovery']['actual_context_sha256'], recovered['verification_context_sha256'])
        self.assertIn('lean-toolchain', recovered['verification_context_files'])
        self.assertEqual(recovered, batch.make_plan(path, only=','.join(recovered['selected']), root=self.repo))
        selected = batch.make_plan(path, only='p2', root=self.repo)
        self.assertEqual(selected['selected'], ['p1', 'p2'])
        self.assertNotIn('resume', selected)
        with self.assertRaisesRegex(ValueError, 'evidence verification context differs.*lean-toolchain'):
            resume.prepare(self.manifest_path, [first], root=self.repo)
        changed, _ = resume.prepare(self.manifest_path, [], previous=state, root=self.repo)
        self.assertEqual(changed['solved'], {})

    def test_context_recovery_does_not_ignore_corrupt_ledger(self):
        state, retry = resume.prepare(self.manifest_path, [self.initial()], root=self.repo)
        path = self.commit_retry(state, retry)
        state['solved'].pop('p1')
        batch.write_json(self.repo / retry['resume']['state_path'], state)
        (self.repo / 'lean-toolchain').write_text('different\n')
        self.commit()
        with self.assertRaisesRegex(ValueError, 'retry ledger differs'):
            batch.make_plan(path, root=self.repo)

    def test_context_recovery_does_not_ignore_changed_original(self):
        state, retry = resume.prepare(self.manifest_path, [self.initial()], root=self.repo)
        path = self.commit_retry(state, retry)
        self.manifest['problems'][1]['candidates'].append({'id': 'new', 'tactics': 'exact True.intro'})
        batch.write_json(self.repo / self.manifest_path, self.manifest)
        (self.repo / 'lean-toolchain').write_text('different\n')
        self.commit()
        with self.assertRaisesRegex(ValueError, 'original batch inputs changed'):
            batch.make_plan(path, root=self.repo)

    def test_modified_original_candidates_require_regeneration(self):
        state, retry = resume.prepare(self.manifest_path, [self.initial()], root=self.repo)
        path = self.commit_retry(state, retry)
        self.manifest['problems'][1]['candidates'].insert(0, {'id': 'new', 'tactics': 'exact True.intro'})
        batch.write_json(self.repo / self.manifest_path, self.manifest)
        self.commit()
        with self.assertRaisesRegex(ValueError, 'original batch inputs changed'):
            batch.make_plan(path, root=self.repo)
        next_state, next_retry = resume.prepare(self.manifest_path, [], previous=state, root=self.repo)
        self.assertEqual(set(next_state['solved']), {'p1', 'p3'})
        self.assertEqual(next_retry['problems'][1]['candidates'][0]['id'], 'new')

    def test_legacy_requires_explicit_opt_in_and_matching_sources(self):
        artifact = self.initial(legacy=True)
        with self.assertRaisesRegex(ValueError, 'legacy evidence lacks context'):
            resume.prepare(self.manifest_path, [artifact], root=self.repo)
        state, _ = resume.prepare(self.manifest_path, [artifact], root=self.repo, allow_legacy=True)
        self.assertEqual(len(state['solved']), 2)
        self.assertTrue(all(e['evidence']['legacy_context_unbound'] for e in state['solved'].values()))
        self.manifest['problems'][1]['timeout_seconds'] = 999
        batch.write_json(self.repo / self.manifest_path, self.manifest)
        self.commit()
        with self.assertRaisesRegex(ValueError, 'legacy evidence inputs differ'):
            resume.prepare(self.manifest_path, [artifact], root=self.repo, allow_legacy=True)

    def test_corrupted_winner_log_rejected_even_with_repacked_zip(self):
        with self.assertRaisesRegex(ValueError, 'winner command did not pass'):
            resume.prepare(self.manifest_path, [self.initial(corrupt=True)], root=self.repo)


if __name__ == '__main__':
    unittest.main()
