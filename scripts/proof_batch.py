#!/usr/bin/env python3
"""Run versioned Lean proof candidates and verification stages in isolated batches.

Exploratory evidence only: never edits an established lock or maturity registry.
The manifest and its scripts are trusted repository code, not a sandbox for
untrusted contributors. Only committed manifests are used in Actions.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import uuid

from run_research_audit import LEAN_COMMIT, MATHLIB_REV, instrument, pinned_lean_env, revision
from run_wire_refinement import audit_log

ROOT = Path(__file__).resolve().parents[1]
ID = re.compile(r'[a-z0-9][a-z0-9-]{0,79}\Z')
MODULE = re.compile(r'[A-Za-z][A-Za-z0-9_]*\Z')
THEOREM = re.compile(r'[A-Za-z_][A-Za-z0-9_.\']*\Z')
MARKER = '{{PROOF}}'
CURRENT = 'research/proof-batches/current.txt'
BATCH_DIR = 'research/proof-batches/'
PASS = {'proved', 'check_passed'}
# Fixed, reviewed setup profiles. A native candidate cannot use an arbitrary
# stale .olean or silently bypass the locked dependency replay.
SUPPORT = {
    'rounded-graph': ('run_rounded_ssa_graph.py', 'rounded-ssa-graph'),
    'rounded-classical': ('run_rounded_ssa_classical.py', 'rounded-ssa-classical'),
}


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def write_json(path, data):
    """Atomic checkpoints. The parent run directory must be exclusively owned."""
    path = Path(path)
    temp = path.with_name(path.name + '.tmp')
    temp.write_text(json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False) + '\n', encoding='utf-8')
    os.replace(temp, path)


def git(*args, root=ROOT):
    return subprocess.check_output(['git', '-C', str(root), *args], text=True).strip()


def inside(root, name):
    root = Path(root).resolve()
    name = Path(name)
    if name.is_absolute() or '..' in name.parts:
        raise ValueError(f'not a relative contained path: {name}')
    path = (root / name).resolve()
    if not path.is_relative_to(root):
        raise ValueError(f'path escapes workspace: {name}')
    return path


def require_id(value):
    if not isinstance(value, str) or not ID.fullmatch(value):
        raise ValueError(f'invalid ID: {value!r}')
    return value


def candidate_body(candidate, root=ROOT):
    if ('tactics' in candidate) == ('proof_file' in candidate):
        raise ValueError('candidate needs exactly one of tactics or proof_file')
    body = (inside(root, candidate['proof_file']).read_text(encoding='utf-8')
            if 'proof_file' in candidate else candidate['tactics'])
    if not isinstance(body, str) or not body.strip():
        raise ValueError('empty tactic candidate')
    return body.strip('\n')


def render(template, body):
    # The marker is the only mutable part of the committed statement. Indent
    # the complete tactic body into its existing `by` block.
    pattern = r'(?m)^([ \t]*)' + re.escape(MARKER) + r'[ \t]*$'
    if template.count(MARKER) != 1 or len(re.findall(pattern, template)) != 1:
        raise ValueError('template must contain exactly one standalone {{PROOF}}')
    return re.sub(pattern, lambda m: '\n'.join(m[1] + s for s in body.splitlines()), template)


def validate_steps(steps):
    if not isinstance(steps, list) or not steps:
        raise ValueError('steps must be a nonempty list of argv arrays')
    for argv in steps:
        if not isinstance(argv, list) or not argv or not all(isinstance(s, str) and s for s in argv):
            raise ValueError('commands must be argv arrays, not shell strings')


def load_manifest(path, root=ROOT):
    root = Path(root).resolve()
    path = inside(root, path)
    manifest = json.loads(path.read_text(encoding='utf-8'))
    if manifest.get('schema_version') != 1:
        raise ValueError('unsupported manifest schema')
    require_id(manifest['batch_id'])
    problems = {}
    modules, names = set(), set()
    sources = {path.relative_to(root).as_posix(): file_sha(path)}
    for p in manifest['problems']:
        pid = require_id(p['id'])
        if pid in problems:
            raise ValueError(f'duplicate problem: {pid}')
        problems[pid] = p
        deps = p.get('depends_on', [])
        if not isinstance(deps, list) or len(set(deps)) != len(deps):
            raise ValueError(f'invalid dependencies: {pid}')
        if not 1 <= p.get('timeout_seconds', 600) <= 14400:
            raise ValueError(f'invalid timeout: {pid}')
        candidates = p['candidates']
        if not candidates or len({require_id(c['id']) for c in candidates}) != len(candidates):
            raise ValueError(f'empty or duplicate candidates: {pid}')
        kind = p.get('kind', 'lean')
        if 'support' in p and (kind != 'lean' or p['support'] not in SUPPORT):
            raise ValueError(f'unknown or invalid support profile: {pid}')
        if kind == 'lean':
            module = p['module']
            if not MODULE.fullmatch(module) or module in modules or module in {'ResearchAudit', 'NativeIntegrity'}:
                raise ValueError(f'invalid or duplicate module: {module}')
            modules.add(module)
            targets = p['theorems']
            if not targets or any(not THEOREM.fullmatch(n) or n in names for n in targets) or len(set(targets)) != len(targets):
                raise ValueError(f'invalid or duplicate theorems: {pid}')
            names.update(targets)
            template = inside(root, p['template'])
            sources[template.relative_to(root).as_posix()] = file_sha(template)
            source = template.read_text(encoding='utf-8')
            for c in candidates:
                render(source, candidate_body(c, root))
                if 'proof_file' in c:
                    f = inside(root, c['proof_file'])
                    sources[f.relative_to(root).as_posix()] = file_sha(f)
        elif kind == 'command':
            validate_steps(p['verify_steps'])
            for c in candidates:
                validate_steps(c['steps'])
            for name in p.get('export_paths', []):
                inside(root, name)
            for gate in p.get('require_json', []):
                if gate.get('root', 'attempt') not in ('attempt', 'repo', 'scratch') or not isinstance(gate['key'], list):
                    raise ValueError(f'invalid JSON gate: {pid}')
                inside(root, gate['path'])
            for item in p.get('collect', []):
                if item.get('root', 'scratch') not in ('scratch', 'repo'):
                    raise ValueError(f'invalid collection root: {pid}')
                inside(root, item['glob'])
        else:
            raise ValueError(f'unknown problem kind: {kind}')
    if not problems:
        raise ValueError('empty batch')
    ordered = []
    pending = dict(problems)
    while pending:
        ready = [pid for pid, p in pending.items() if set(p.get('depends_on', [])) <= set(ordered)]
        if not ready:
            raise ValueError(f'unknown or cyclic dependencies: {sorted(pending)}')
        ordered.extend(ready)
        for pid in ready:
            del pending[pid]
    module_to_id = {p['module']: pid for pid, p in problems.items() if p.get('kind', 'lean') == 'lean'}
    for pid, p in problems.items():
        if p.get('kind', 'lean') == 'lean':
            src = inside(root, p['template']).read_text(encoding='utf-8')
            imports = set(re.findall(r'(?m)^\s*(?:public\s+)?import\s+([A-Za-z][\w.]*)', src))
            if not {module_to_id[m] for m in imports & module_to_id.keys()} <= closure(problems, [pid]) - {pid}:
                raise ValueError(f'undeclared batch import: {pid}')
    return manifest, problems, ordered, sources


def closure(problems, selected):
    todo, seen = list(selected), set()
    while todo:
        pid = todo.pop()
        if pid not in problems:
            raise ValueError(f'unknown problem: {pid}')
        if pid not in seen:
            seen.add(pid)
            todo.extend(problems[pid].get('depends_on', []))
    return seen


def partition(problems, ordered, selected, shards):
    """Weakly connected DAG components stay together; no cross-runner imports."""
    if not 1 <= shards <= 32:
        raise ValueError('shards must be between 1 and 32')
    adjacency = {pid: set() for pid in selected}
    for pid in selected:
        for d in problems[pid].get('depends_on', []):
            adjacency[pid].add(d)
            adjacency[d].add(pid)
    unseen, components = set(selected), []
    while unseen:
        todo, component = [min(unseen)], set()
        while todo:
            pid = todo.pop()
            if pid not in component:
                component.add(pid)
                todo.extend(adjacency[pid] - component)
        unseen -= component
        components.append(component)
    bins = [set() for _ in range(min(shards, len(components)))]
    for component in sorted(components, key=lambda x: (-len(x), min(x))):
        min(bins, key=len).update(component)
    return [{'index': i, 'problems': [p for p in ordered if p in group],
             'needs_mathlib': any(problems[p].get('kind', 'lean') == 'lean' or problems[p].get('mathlib', False) or problems[p].get('native', False) for p in group),
             'needs_native': any(problems[p].get('native', False) or problems[p].get('support') for p in group)}
            for i, group in enumerate(bins)]



def verification_context_snapshot(root=ROOT):
    """Fingerprint committed non-batch code, pins and verification machinery.

    Batch source changes are checked separately per problem and dependency.
    Any other tracked change conservatively invalidates carried evidence.
    """
    raw = subprocess.check_output(['git', '-C', str(root), 'ls-files', '-s', '-z'])
    entries = []
    for row in raw.split(b'\0'):
        if not row:
            continue
        meta, name = row.split(b'\t', 1)
        if meta.split()[-1] != b'0':
            raise ValueError('unmerged verification context')
        if not name.startswith(BATCH_DIR.encode()):
            entries.append(row)
    # Preserve the original fingerprint algorithm, but include a diagnostic
    # inventory so a different checkout can be reconciled without guessing.
    entries.sort()
    files = {}
    for row in entries:
        meta, name = row.split(b'\t', 1)
        mode, oid, _ = meta.split()
        files[name.decode('utf-8', errors='backslashreplace')] = {
            'mode': mode.decode('ascii'), 'blob': oid.decode('ascii')}
    return sha(b'\0'.join(entries)), files


def verification_context(root=ROOT):
    return verification_context_snapshot(root)[0]


def verify_resume(manifest, context, root=ROOT):
    resume = manifest.get('resume')
    if resume is None:
        return None
    if resume.get('context_sha256') != context:
        raise ValueError('retry context changed; regenerate from original manifest and evidence')
    state_name = resume['state_path']
    git('ls-files', '--error-unmatch', state_name, root=root)
    state = json.loads(inside(root, state_name).read_text(encoding='utf-8'))
    state_digest = sha(json.dumps(state, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode())
    if state_digest != resume['state_sha256']:
        raise ValueError('retry ledger differs from generated state')
    original, problems, ordered, sources = load_manifest(resume['original_manifest'], root)
    source_digest = sha(json.dumps(sources, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode())
    if (original.get('resume') is not None or original['batch_id'] != manifest['batch_id']
            or source_digest != resume.get('original_inputs_sha256')):
        raise ValueError('original batch inputs changed; regenerate the retry manifest')
    for name in sources:
        git('ls-files', '--error-unmatch', name, root=root)
    targets, replay, skipped = (set(resume[k]) for k in ('unresolved_targets', 'replay_prerequisites', 'skipped'))
    if (targets & replay or targets & skipped or replay & skipped
            or targets | replay | skipped != set(ordered)
            or closure(problems, targets) != targets | replay
            or resume['previously_proved'] != len(replay | skipped)
            or resume['original_total'] != len(ordered)
            or set(state['solved']) != replay | skipped
            or set(state['unresolved']) != targets
            or set(state['replay_prerequisites']) != replay
            or set(state['skipped']) != skipped
            or state['context_sha256'] != context
            or state['manifest'] != resume['original_manifest']
            or {p['id'] for p in manifest['problems']} != targets | replay):
        raise ValueError('retry partition differs from original dependency closure')
    for p in manifest['problems']:
        op = problems[p['id']]
        if {k: v for k, v in p.items() if k != 'candidates'} != {k: v for k, v in op.items() if k != 'candidates'}:
            raise ValueError('retry problem differs from original: ' + p['id'])
        if p['id'] in replay:
            if (len(p['candidates']) != 1 or p['candidates'][0] not in op['candidates']
                    or p['candidates'][0] != state['solved'][p['id']]['candidate']):
                raise ValueError('invalid pinned prerequisite: ' + p['id'])
        elif p['candidates'] != op['candidates']:
            raise ValueError('retry candidates differ from original: ' + p['id'])
    return resume

def make_plan(manifest_path, only='', shards=1, root=ROOT):
    root = Path(root).resolve()
    if manifest_path == 'current':
        git('ls-files', '--error-unmatch', CURRENT, root=root)
        manifest_path = inside(root, CURRENT).read_text(encoding='utf-8').strip()
    manifest, problems, ordered, sources = load_manifest(manifest_path, root)
    if git('status', '--porcelain', '--untracked-files=no', root=root):
        raise ValueError('commit tracked changes before planning a proof batch')
    # Explicitly require every manifest input to be committed, including proof files.
    for name in sources:
        git('ls-files', '--error-unmatch', name, root=root)
    context, context_files = verification_context_snapshot(root)
    recovery = None
    saved = manifest.get('resume')
    if saved is not None and saved.get('context_sha256') != context:
        # A stale checkout cannot safely skip any previously solved target.
        # Validate the old ledger and original inputs *without* accepting the
        # old context as current. Corrupt evidence or changed batch statements
        # must still fail closed. Then schedule a fresh original-manifest run.
        verify_resume(manifest, saved['context_sha256'], root)
        recovery = {'reason': 'verification_context_changed',
                    'requested_manifest': inside(root, manifest_path).relative_to(root).as_posix(),
                    'expected_context_sha256': saved['context_sha256'],
                    'actual_context_sha256': context,
                    'previous_results_reused': False}
        manifest_path = saved['original_manifest']
        manifest, problems, ordered, sources = load_manifest(manifest_path, root)
    resume = verify_resume(manifest, context, root)
    selected = closure(problems, [x.strip() for x in only.split(',') if x.strip()] if only.strip() else ordered)
    if not selected:
        raise ValueError('no selected problems')
    return {'schema_version': 1, 'batch_id': manifest['batch_id'], 'commit': git('rev-parse', 'HEAD', root=root),
            'manifest': inside(root, manifest_path).relative_to(root).as_posix(), 'input_sha256': sources,
            'verification_context_sha256': context, 'verification_context_files': context_files,
            **({'resume': resume} if resume is not None else {}),
            **({'context_recovery': recovery} if recovery is not None else {}),
            'selected': [p for p in ordered if p in selected],
            'shards': partition(problems, ordered, selected, shards)}


def run_step(argv, cwd, env, log, timeout, record):
    log = Path(log)
    started = time.monotonic()
    row = {'argv': list(argv), 'cwd': str(cwd), 'log': log.name, 'started_at': now(), 'timeout_seconds': max(0, timeout), 'status': 'running'}
    record(row)
    if timeout <= 0:
        row.update(status='timeout', returncode=None, seconds=0, finished_at=now())
        log.write_text('Budget exhausted before command start.\n', encoding='utf-8')
        record(row)
        return False
    try:
        with log.open('wb') as f:
            proc = subprocess.Popen(argv, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT,
                                    start_new_session=(os.name == 'posix'))
            try:
                code = proc.wait(timeout=timeout)
                status = 'passed' if code == 0 else 'failed'
            except subprocess.TimeoutExpired:
                if os.name == 'posix':
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                else:
                    proc.kill()
                code = proc.wait()
                status = 'timeout'
    except OSError as exc:
        log.write_text(str(exc) + '\n', encoding='utf-8')
        status, code = 'runner_error', None
    row.update(status=status, returncode=code, seconds=round(time.monotonic()-started, 3), finished_at=now(), log_sha256=file_sha(log))
    record(row)
    return status == 'passed'


def tool_env(mathlib, accepted, auditor):
    env = pinned_lean_env(CARGO_NET_OFFLINE='true')
    version = subprocess.check_output(['lean', '--version'], env=env, cwd=auditor, text=True).strip()
    if LEAN_COMMIT not in version:
        raise ValueError('unexpected Lean version: ' + version)
    if revision(mathlib) != MATHLIB_REV:
        raise ValueError('unexpected Mathlib revision')
    manifest = json.loads((mathlib / 'lake-manifest.json').read_text(encoding='utf-8'))
    libs = [mathlib / '.lake/build/lib/lean']
    if not libs[0].is_dir():
        raise ValueError('Mathlib compiled cache missing')
    for package in manifest['packages']:
        pkg = mathlib / manifest['packagesDir'] / package['name']
        if revision(pkg) != package['rev']:
            raise ValueError('unexpected Mathlib dependency revision: ' + package['name'])
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(lib)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [accepted, auditor, *libs]))
    return env, {'lean': version, 'mathlib': MATHLIB_REV, 'mathlib_manifest_sha256': file_sha(mathlib / 'lake-manifest.json')}


def prepare_support(profile, work, out, env, args, deadline):
    """Replay the locked native chain once per shard, not per theorem.

    This is deliberately separate from exploratory candidate compilation.
    No bootstrap flags, no modification of existing contract locks and no
    externally supplied compiled modules are accepted.
    """
    if not all((args.mathlib, args.aeneas, args.nightly)):
        raise ValueError('native support requires Mathlib, Aeneas and nightly sysroot')
    runner, scope = SUPPORT[profile]
    path = work / ('support-' + profile)
    evidence = out / 'support' / profile
    evidence.mkdir(parents=True)
    cmd = [sys.executable, str(ROOT / 'scripts' / runner), '--mathlib', str(args.mathlib),
           '--aeneas', str(args.aeneas), '--nightly', str(args.nightly),
           '--output', str(path), '--memory-mib', str(args.memory_mib), '--timeout', '1200']
    record = {}
    def update(row):
        record.update(row)
        write_json(evidence / 'setup.json', record)
    passed = run_step(cmd, ROOT, pinned_lean_env(CARGO_NET_OFFLINE='true'),
                      evidence / 'build.log', deadline-time.monotonic(), update)
    # Keep detailed diagnostics and reports, but never upload multi-GB .oleans.
    if path.exists():
        for f in path.rglob('*'):
            if f.is_file() and (f.name == 'report.json' or f.suffix == '.log'):
                dest = evidence / 'audit' / f.relative_to(path)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(f, dest)
    report = path / 'report.json'
    lock = ROOT / 'research' / 'verification' / scope / 'contracts.lock.json'
    if not passed or not report.is_file():
        raise ValueError('native support replay failed: ' + profile)
    data = json.loads(report.read_text(encoding='utf-8'))
    if data.get('status') != 'passed' or data.get('contract_fingerprints') != json.loads(lock.read_text(encoding='utf-8')):
        raise ValueError('native support did not reproduce locked contracts: ' + profile)
    # Each official audit places its compiled modules in the stage's build dir.
    dirs = sorted((p for p in path.rglob('build') if p.is_dir()), key=lambda p: (len(p.parts), str(p)))
    alib = args.aeneas / 'backends/lean/.lake/build/lib/lean'
    if not dirs or not (alib / 'Aeneas.olean').is_file():
        raise ValueError('compiled native support missing')
    # Put audited modules before external mathlib, but after candidate modules
    # and identical kernel auditor modules already prepared by the runner.
    old = env['LEAN_PATH'].split(os.pathsep)
    env['LEAN_PATH'] = os.pathsep.join([*old[:2], *map(str, dirs), str(alib), *old[2:]])
    write_json(evidence / 'completed.json', {'status': 'passed', 'profile': profile,
        'lock_sha256': file_sha(lock), 'report_sha256': file_sha(report),
        'target_theorems': data['target_theorems']})


def expand(argv, values):
    # Only declared placeholders expand; literal braces in scripts are preserved.
    result = []
    for arg in argv:
        for k, v in values.items():
            arg = arg.replace('{' + k + '}', str(v))
        result.append(arg)
    return result


def check_json_gates(problem, repo, attempt, scratch):
    for gate in problem.get('require_json', []):
        root = {'repo': repo, 'attempt': attempt, 'scratch': scratch}[gate.get('root', 'attempt')]
        value = json.loads(inside(root, gate['path']).read_text(encoding='utf-8'))
        for key in gate['key']:
            value = value[key]
        if value != gate['equals']:
            raise ValueError(f'JSON verification gate failed: {gate["path"]} {gate["key"]}')


def lean_attempt(p, c, attempt, scratch, accepted, env, args, step):
    template = inside(ROOT, p['template']).read_text(encoding='utf-8')
    source = render(template, candidate_body(c))
    module = p['module']
    path = attempt / (module + '.lean')
    path.write_text(source, encoding='utf-8')
    # Audit the exact candidate source in a private module directory. Only a
    # kernel-audited .olean may be made available to subsequent problems.
    audit_src = instrument(source.encode(), p['theorems'], native_contracts=True)
    (attempt / 'audited.lean.txt').write_bytes(audit_src)
    src = scratch / path.name
    src.write_bytes(audit_src)
    command = ['lean', '-j1', f'-M{args.memory_mib}', '-DwarningAsError=true',
               f'--root={scratch}', '-o', module + '.olean', path.name]
    if not step(command, scratch, env, 'lean.log'):
        return None
    details = audit_log((attempt / 'lean.log').read_text(encoding='utf-8'), p['theorems'], module)
    if details['unsafe'] or details['compiler_generated_partial']:
        raise ValueError('unexpected unsafe or partial candidate declarations')
    # The type hash is exploratory, NOT a repository native contract lock.
    types = {row['name']: sha(json.dumps({k: row[k] for k in ('levels', 'type')}, sort_keys=True).encode())
             for row in details['kernel_declarations'] if row['name'] in p['theorems']}
    if set(types) != set(p['theorems']):
        raise ValueError('missing theorem kernel types')
    write_json(attempt / 'kernel-audit.json', details)
    for compiled in scratch.glob(module + '.olean*'):
        shutil.copy2(compiled, accepted / compiled.name)
    if not (accepted / (module + '.olean')).is_file():
        raise ValueError('successful proof has no importable compiled module')
    return {'status': 'proved', 'source_sha256': file_sha(path), 'theorem_type_sha256': types,
            'theorems': p['theorems'], 'axioms': details['axioms'], 'solution': path.name}


def command_attempt(p, c, attempt, scratch, args, commit, dep_paths, step):
    # Candidate commands run in a private checkout. The real repository and
    # other candidates' source trees cannot be overwritten by ordinary steps.
    repo = scratch / 'repo'
    env = pinned_lean_env(CARGO_NET_OFFLINE='true')
    env['PROOF_BATCH_DEPENDENCIES'] = json.dumps({k: str(v) for k, v in dep_paths.items()})
    # Avoid passing Actions tokens to exploratory command steps.
    for secret in ('GH_TOKEN', 'GITHUB_TOKEN', 'ACTIONS_RUNTIME_TOKEN'):
        env.pop(secret, None)
    if not step(['git', 'clone', '--shared', '--quiet', '--no-checkout', str(ROOT), str(repo)], scratch, env, 'checkout-clone.log'):
        return None
    if not step(['git', 'checkout', '--quiet', '--detach', commit], repo, env, 'checkout-commit.log'):
        return None
    vals = {'repo': repo, 'attempt': attempt, 'mathlib': args.mathlib or '', 'aeneas': args.aeneas or '',
            'nightly': args.nightly or '', 'memory_mib': args.memory_mib, 'python': sys.executable, 'scratch': scratch}
    vals.update({'dependency:' + k: v for k, v in dep_paths.items()})
    # Preserve diagnostics even if a candidate fails. Select only requested
    # files, rather than multi-gigabyte build trees or arbitrary checkout data.
    try:
        for prefix, commands in [('solve', c['steps']), ('verify', p['verify_steps'])]:
            for i, argv in enumerate(commands, 1):
                if not step(expand(argv, vals), repo, env, f'{prefix}-{i:03d}.log'):
                    return None
        check_json_gates(p, repo, attempt, scratch)
        changed = git('diff', '--name-only', 'HEAD', root=repo).splitlines()
        protected = [name for name in changed if name.endswith('lock.json') or name.endswith('/maturity.json')]
        if protected:
            raise ValueError(f'candidate changed established lock or maturity registry: {protected}')
    finally:
        collected = []
        for item in p.get('collect', []):
            kind = item.get('root', 'scratch')
            origin = scratch if kind == 'scratch' else repo
            for source in sorted(origin.glob(item['glob'])):
                relative = source.relative_to(origin)
                if not source.is_file() or source.is_symlink() or not source.resolve().is_relative_to(origin.resolve()):
                    continue
                dest = attempt / 'collected' / kind / relative
                if not dest.exists():
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(source, dest)
                    collected.append({'path': str(dest.relative_to(attempt)), 'sha256': file_sha(dest)})
        write_json(attempt / 'collected.json', collected)
    exports = p.get('export_paths', [])
    if exports:
        for name in exports:
            if not inside(repo, name).exists():
                raise ValueError('missing declared export: ' + name)
        if not step(['git', 'add', '-N', '--', *exports], repo, env, 'export-index.log'):
            return None
        patch = subprocess.check_output(['git', '-C', str(repo), 'diff', '--binary', 'HEAD', '--', *exports])
        (attempt / 'solution.patch').write_bytes(patch)
    return {'status': 'check_passed', 'solution': 'solution.patch' if exports else None,
            'note': 'Declared verifier commands passed; not an automatic theorem or L4 certification.'}


def run_batch(args):
    plan = json.loads(args.plan.read_text(encoding='utf-8'))
    if git('status', '--porcelain', '--untracked-files=no'):
        raise ValueError('tracked changes differ from planned checkout')
    if plan['commit'] != git('rev-parse', 'HEAD'):
        raise ValueError('plan commit differs from checkout')
    manifest, problems, ordered, sources = load_manifest(plan['manifest'])
    if sources != plan['input_sha256']:
        raise ValueError('plan source hashes differ')
    context, context_files = verification_context_snapshot()
    if plan.get('verification_context_sha256', context) != context:
        raise ValueError('plan verification context differs')
    if plan.get('verification_context_files', context_files) != context_files:
        raise ValueError('plan verification context inventory differs')
    if plan.get('context_recovery'):
        # Reproduce the fallback from its committed retry, including the
        # original selection and the explicit refusal to reuse old results.
        recovered = make_plan(plan['context_recovery']['requested_manifest'],
                              ','.join(plan['selected']), len(plan['shards']))
        if recovered != plan:
            raise ValueError('plan context recovery differs from checkout')
    if verify_resume(manifest, context) != plan.get('resume'):
        raise ValueError('plan retry metadata differs')
    expected = partition(problems, ordered, set(plan['selected']), len(plan['shards']))
    if expected != plan['shards'] or closure(problems, plan['selected']) != set(plan['selected']):
        raise ValueError('plan dependency assignment differs')
    shard = plan['shards'][args.shard]
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    write_json(out / 'plan.json', plan)
    for name in sources:
        dest = out / 'inputs' / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(inside(ROOT, name), dest)
    summary = {'schema_version': 1, 'batch_id': plan['batch_id'], 'commit': plan['commit'],
               'run_id': os.environ.get('GITHUB_RUN_ID') or args.run_id or 'local-' + uuid.uuid4().hex,
               'run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT', '1'),
               'shard': args.shard, 'shards': len(plan['shards']), 'started_at': now(), 'status': 'running',
               'problems': {pid: {'status': 'not_run', 'attempts': []} for pid in shard['problems']}}
    if plan.get('context_recovery'):
        summary['context_recovery'] = plan['context_recovery']
    if plan.get('resume'):
        summary['resume'] = plan['resume']
        for pid, row in summary['problems'].items():
            row['resume_role'] = 'replay_prerequisite' if pid in plan['resume']['replay_prerequisites'] else 'unresolved_target'
    checkpoint = lambda: write_json(out / 'summary.json', summary)
    checkpoint()
    batch_started = time.monotonic()
    deadline = batch_started + args.budget_seconds
    scratch_parent = args.scratch.resolve() if args.scratch else None
    if scratch_parent:
        scratch_parent.mkdir(parents=True, exist_ok=True)
    try:
        with tempfile.TemporaryDirectory(prefix='axiomad-proof-batch-', dir=scratch_parent) as tmp:
            work = Path(tmp)
            accepted, auditor = work / 'accepted', work / 'auditor'
            accepted.mkdir(); auditor.mkdir()
            env = pinned_lean_env()
            if any(problems[pid].get('kind', 'lean') == 'lean' for pid in shard['problems']):
                if not args.mathlib:
                    raise ValueError('Lean problems require --mathlib')
                env, summary['toolchain'] = tool_env(args.mathlib, accepted, auditor)
                setup = []
                for name in ('ResearchAudit', 'NativeIntegrity'):
                    shutil.copy2(ROOT / 'scripts' / (name + '.lean'), auditor)
                    row = {}
                    def record_setup(update):
                        row.update(update)
                        write_json(out / 'setup.json', setup)
                    setup.append(row)
                    if not run_step(['lean', '-j1', f'-M{args.memory_mib}', '-DwarningAsError=true', f'--root={auditor}',
                                     '-o', name + '.olean', name + '.lean'], auditor, env, out / (name + '.log'),
                                    min(300, deadline-time.monotonic()), record_setup):
                        raise ValueError('kernel audit setup failed: ' + name)
            support_status = {}
            for pid in shard['problems']:
                p = problems[pid]
                row = summary['problems'][pid]
                folder = out / 'problems' / pid
                folder.mkdir(parents=True)
                write_json(folder / 'problem.json', p)
                blocked = [d for d in p.get('depends_on', []) if summary['problems'][d]['status'] not in PASS]
                profile = p.get('support')
                if not blocked and profile and profile not in support_status and time.monotonic() < deadline:
                    try:
                        prepare_support(profile, work, out, env, args, deadline)
                        support_status[profile] = 'passed'
                    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
                        support_status[profile] = str(exc)
                    summary['support'] = dict(support_status)
                    checkpoint()
                problem_started = time.monotonic()
                row['started_at'] = now()
                if blocked:
                    row.update(status='blocked', blocked_by=blocked)
                elif profile and support_status.get(profile) not in (None, 'passed'):
                    row.update(status='blocked', reason='native support failed: ' + support_status[profile])
                elif time.monotonic() >= deadline:
                    row.update(status='not_run', reason='shard budget exhausted')
                else:
                    row['status'] = 'running'; checkpoint()
                    for i, c in enumerate(p['candidates'], 1):
                        if time.monotonic() >= deadline:
                            break
                        attempt = folder / f'{i:03d}-{c["id"]}'
                        attempt.mkdir()
                        attempt_started = time.monotonic()
                        details = {'id': c['id'], 'started_at': now(), 'status': 'running', 'steps': [],
                                   'path': str(attempt.relative_to(out)), 'candidate': c}
                        row['attempts'].append(details)
                        write_json(attempt / 'attempt.json', details); checkpoint()
                        end = min(deadline, time.monotonic() + p.get('timeout_seconds', 600))
                        def step(argv, cwd, env, log):
                            record = {}; details['steps'].append(record)
                            def update(r):
                                record.update(r)
                                write_json(attempt / 'attempt.json', details)
                                checkpoint()
                            return run_step(argv, cwd, env, attempt / log, end-time.monotonic(), update)
                        with tempfile.TemporaryDirectory(prefix='candidate-', dir=work) as candidate_tmp:
                            try:
                                scratch = Path(candidate_tmp)
                                dep_paths = {d: out / summary['problems'][d]['winner_path'] for d in p.get('depends_on', [])}
                                result = (lean_attempt(p, c, attempt, scratch, accepted, env, args, step)
                                          if p.get('kind', 'lean') == 'lean' else
                                          command_attempt(p, c, attempt, scratch, args, plan['commit'], dep_paths, step))
                                details.update(result or {'status': 'failed'})
                            except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
                                details.update(status='failed', error=str(exc))
                        details['finished_at'] = now()
                        details['elapsed_seconds'] = round(time.monotonic() - attempt_started, 3)
                        write_json(attempt / 'attempt.json', details)
                        if details['status'] in PASS:
                            row.update(status=details['status'], winner=c['id'], winner_path=details['path'])
                            write_json(folder / 'solution.json', details)
                            checkpoint()
                            break
                        checkpoint()
                    if row['status'] == 'running':
                        row['status'] = 'failed' if len(row['attempts']) == len(p['candidates']) else 'not_run'
                row['finished_at'] = now()
                row['elapsed_seconds'] = round(time.monotonic() - problem_started, 3)
                write_json(folder / 'result.json', row)
                checkpoint()
                print(f'{pid}: {row["status"]}', flush=True)
        summary['status'] = 'passed' if all(r['status'] in PASS for r in summary['problems'].values()) else 'incomplete'
    except BaseException as exc:
        summary.update(status='runner_error', error=str(exc))
        raise
    finally:
        summary['finished_at'] = now()
        summary['elapsed_seconds'] = round(time.monotonic() - batch_started, 3)
        summary['counts'] = {s: sum(r['status'] == s for r in summary['problems'].values()) for s in ('proved', 'check_passed', 'failed', 'blocked', 'not_run', 'running')}
        checkpoint()
        if summary['status'] == 'passed':
            write_json(out / 'completed.json', {'status': 'passed', 'batch_id': plan['batch_id'], 'commit': plan['commit'],
                       'run_id': summary['run_id'], 'run_attempt': summary['run_attempt'], 'shard': args.shard,
                       'summary_sha256': file_sha(out / 'summary.json'), 'completed_at': now(), 'l4_promoted': False})
    return 0 if summary['status'] == 'passed' else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='command', required=True)
    p = subs.add_parser('plan')
    p.add_argument('--manifest', required=True); p.add_argument('--only', default='')
    p.add_argument('--shards', type=int, default=1); p.add_argument('--output', type=Path, required=True)
    p.add_argument('--github-output', type=Path)
    r = subs.add_parser('run')
    r.add_argument('--plan', type=Path, required=True); r.add_argument('--shard', type=int, default=0)
    r.add_argument('--output', type=Path, required=True); r.add_argument('--scratch', type=Path)
    r.add_argument('--run-id', help='Optional shared identity for local shards')
    for name in ('mathlib', 'aeneas', 'nightly'):
        r.add_argument('--' + name, type=lambda s: Path(s).resolve())
    r.add_argument('--memory-mib', type=int, default=8192); r.add_argument('--budget-seconds', type=int, default=14400)
    args = parser.parse_args()
    try:
        if args.command == 'plan':
            plan = make_plan(args.manifest, args.only, args.shards)
            args.output.parent.mkdir(parents=True, exist_ok=True)
            if args.output.exists():
                raise ValueError('refusing to overwrite plan')
            write_json(args.output, plan)
            if 'context_recovery' in plan:
                recovery = plan['context_recovery']
                print('WARNING: stale retry verification context; scheduling fresh original-manifest checks. '
                      'No previous results are reused. '
                      f'Expected {recovery["expected_context_sha256"]}; '
                      f'actual {recovery["actual_context_sha256"]}.', file=sys.stderr)
            if args.github_output:
                matrix = {'include': [{'shard': s['index'], 'needs_mathlib': s['needs_mathlib'], 'needs_native': s['needs_native']} for s in plan['shards']]}
                with args.github_output.open('a', encoding='utf-8') as f:
                    f.write('matrix=' + json.dumps(matrix, separators=(',', ':')) + '\n')
                    f.write('plan_sha256=' + file_sha(args.output) + '\n')
            return 0
        if min(args.memory_mib, args.budget_seconds) <= 0 or args.shard < 0:
            raise ValueError('positive memory, budget, nonnegative shard required')
        return run_batch(args)
    except (OSError, ValueError, KeyError, IndexError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    raise SystemExit(main())
