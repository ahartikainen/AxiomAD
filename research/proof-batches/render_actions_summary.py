#!/usr/bin/env python3
"""Compact Actions presentation only; never grant or change proof acceptance."""

import html
import json
import os
from pathlib import Path


COUNTS = ('proved', 'check_passed', 'failed', 'blocked', 'not_run', 'running')


def load(path):
    try:
        return json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {}


def text(value):
    # Manifest labels are data, not Markdown, HTML or workflow commands.
    return html.escape(str(value).replace('\r', ' ').replace('\n', ' ')).replace('`', '&#96;')


def render(root, *, solve, collect, upload, finalize, artifact_url):
    collection = load(root / 'collection.json')
    summary = load(root / 'combined-summary.json')
    timing = load(root / 'workflow-timing.json')
    lines = ['## Proof batch']
    if collection:
        counts = collection.get('counts', {})
        n = {key: counts.get(key, 0) for key in COUNTS}
        passed = n['proved'] + n['check_passed']
        total = sum(n.values())
        collected = len(collection.get('collected_shards', []))
        expected = len(collection.get('expected_shards', []))
        complete = (expected > 0 and collected == expected
                    and collection.get('all_shards_collected') is True
                    and not collection.get('missing_shards'))
        ok = (collection.get('proof_batch_status') == 'passed' and complete
              and total > 0 and passed == total and solve == 'success'
              and collect == upload == finalize == 'success')
        categories = ', '.join(label for value, label in (
            (n['proved'], f"{n['proved']} direct proof targets"),
            (n['check_passed'], f"{n['check_passed']} audit checks")) if value)
        breakdown = f' ({categories})' if categories else ''
        lines += [f"**{'Passed' if ok else 'Attention needed'}** — {text(collection.get('batch_id', 'unknown'))}",
                  f"{passed}/{total} targets passed{breakdown} · "
                  f"{collected}/{expected} shards · {n['failed']} failed · {n['blocked']} blocked · "
                  f"{n['not_run'] + n['running']} unfinished"]
        if collection.get('missing_shards'):
            lines.append('Missing shards: ' + text(', '.join(map(str, collection['missing_shards']))))
        seconds = timing.get('solve_wall_seconds')
        if timing.get('all_expected_solve_timings_complete') and isinstance(seconds, (int, float)):
            lines.append(f'Solve wall time: {seconds / 60:.1f} min.')
        if not ok:
            bad = [(name, row.get('status', 'unknown'))
                   for batch in summary.get('batches', [])
                   for name, row in batch.get('problems', {}).items()
                   if row.get('status') not in ('proved', 'check_passed')]
            if bad:
                lines += ['Outstanding targets:']
                lines += [f'- `{text(name)}` — {text(status)}' for name, status in bad[:8]]
                if len(bad) > 8:
                    lines.append(f'- {len(bad) - 8} more in combined evidence.')
    else:
        lines.append('**Attention needed** — no collection report was produced.')
    # Publication is deliberately distinct from proof success. In particular,
    # missing/failed finalization must not appear as a verified download.
    if upload == finalize == 'success' and artifact_url.startswith('https://github.com/'):
        lines.append(f'[Download combined ZIP]({artifact_url}) — replacement verified; see job log for cleanup receipt.')
    elif upload == 'success':
        lines.append('Combined artifact uploaded; publication/cleanup not confirmed. Inspect the collector log before relying on it.')
    else:
        lines.append('Combined ZIP unavailable. Inspect job logs and retained shard artifacts.')
    if (solve, collect, upload, finalize) != ('success',) * 4:
        lines.append(f'Stages: solve={text(solve)}, collect={text(collect)}, upload={text(upload)}, verify/cleanup={text(finalize)}.')
    return '\n\n'.join(lines) + '\n'


def main():
    root = Path(os.environ['RUNNER_TEMP']) / 'combined-evidence'
    result = render(root, solve=os.environ.get('SOLVE_RESULT', 'unknown'),
                    collect=os.environ.get('COLLECT_OUTCOME', 'unknown'),
                    upload=os.environ.get('UPLOAD_OUTCOME', 'unknown'),
                    finalize=os.environ.get('FINALIZE_OUTCOME', 'unknown'),
                    artifact_url=os.environ.get('ARTIFACT_URL', ''))
    with open(os.environ['GITHUB_STEP_SUMMARY'], 'a', encoding='utf-8') as output:
        output.write(result)


if __name__ == '__main__':
    main()
