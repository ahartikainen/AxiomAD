#!/usr/bin/env python3
"""Conservative scheduling only; never grant or update native certification."""

import os
import re
import subprocess
from pathlib import Path


# These directories must remain outside the certified dependency graph.
# Remove an exemption before promoting any dependency from it into production.
STAGED_PREFIXES = (b'research/l4-campaign/', b'research/proof-batches/')
# These tools are specific to collecting proof-batch development evidence.
BATCH_ONLY = frozenset({
    b'.github/workflows/proof-batch.yml',
    b'scripts/proof_batch_artifacts.py',
    b'scripts/proof_batch_collect_run.py',
    b'scripts/test_proof_batch.py',
})
WORKFLOW = b'.github/workflows/native-refinement.yml'
# One exact migration from the workflow audited in run 49188183924.
# Future workflow or gate edits are protected, not generally allowlisted.
INSTALL_FILES = {
    WORKFLOW: b'M',
    b'scripts/native_ci_scope.py': b'A',
    b'scripts/test_native_ci_scope.py': b'A',
}
INSTALL_OLD = 'a80f4144c44bd209abf60865ac7b2c1787c359ee'
INSTALL_NEW = '232d4f86c019f3ab449b486c6e52bec9da4a4311'
SHA = re.compile(r'[0-9a-f]{40}\Z')


def git(root, *args):
    return subprocess.check_output(
        ['git', *args], cwd=root, stderr=subprocess.PIPE, timeout=30,
    )


def object_id(root, revision):
    return git(root, 'rev-parse', '--verify', revision).decode('ascii').strip()


def changes(root, base, head):
    # Inspect the complete tree diff, not GitHub's truncated path-filter list.
    # A rename is a deletion and an addition so neither endpoint can be hidden.
    raw = git(root, 'diff', '--name-status', '-z', '--no-renames',
              '--no-ext-diff', '--no-textconv', base, head, '--')
    if not raw:
        return {}
    fields = raw.split(b'\0')
    if fields.pop() != b'' or len(fields) % 2:
        raise ValueError('malformed Git name-status output')
    result = {}
    for status, path in zip(fields[::2], fields[1::2]):
        if status not in (b'A', b'D', b'M', b'T') or not path or path in result:
            raise ValueError('unexpected Git change entry')
        result[path] = status
    return result


def staged_only(path):
    return path.startswith(STAGED_PREFIXES) or path in BATCH_ONLY


def decide(root, event, base, head):
    """Return (requires_full_audit, reason). Uncertainty always requires audit."""
    if event == 'workflow_dispatch':
        return True, 'manual dispatch requests a full audit'
    if event not in ('push', 'pull_request'):
        return True, 'unknown event'
    if any(not SHA.fullmatch(ref or '') or ref == '0' * 40 for ref in (base, head)):
        return True, 'missing, new-branch or invalid comparison SHA'
    try:
        if object_id(root, 'HEAD') != head:
            return True, 'checkout does not match the event commit'
        # GitHub PR checkouts normally use the synthetic merge commit. If the
        # base is unavailable or not an ancestor (e.g. force push), audit fully.
        git(root, 'merge-base', '--is-ancestor', base, head)
        changed = changes(root, base, head)
        if not changed:
            return True, 'empty comparison; conservative full audit'
        protected = {path: status for path, status in changed.items()
                     if status == b'T' or not staged_only(path)}
        if not protected:
            return False, f'only {len(changed)} staged/development paths changed'
        if protected == INSTALL_FILES:
            workflow = WORKFLOW.decode('ascii')
            if (object_id(root, f'{base}:{workflow}') == INSTALL_OLD
                    and object_id(root, f'{head}:{workflow}') == INSTALL_NEW):
                return False, 'exact one-time scheduling migration and staged paths only'
        names = ', '.join(repr(os.fsdecode(path)) for path in sorted(protected)[:8])
        return True, f'{len(protected)} protected or unclassified paths changed: {names}'
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        return True, f'comparison unavailable ({type(error).__name__})'


def main():
    run, reason = decide(Path.cwd(), os.getenv('GITHUB_EVENT_NAME', ''),
                         os.getenv('BASE_SHA', ''), os.getenv('GITHUB_SHA', ''))
    value = 'true' if run else 'false'
    print(f'run_native={value}: {reason}')
    # Never label a skipped audit as passing or produce a certification receipt.
    with open(os.environ['GITHUB_OUTPUT'], 'a', encoding='utf-8') as output:
        output.write(f'run_native={value}\n')


if __name__ == '__main__':
    main()
