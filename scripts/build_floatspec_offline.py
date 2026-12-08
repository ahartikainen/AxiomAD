#!/usr/bin/env python3
"""Build FloatSpec against the pinned local AxiomAD Lean/Mathlib toolchain.

No network, no Lake update, no modifications to FloatSpec source. Compile
local imports once in dependency order, preserving upstream package options.
Cache only successful builds with matching source/dependency/artifact hashes.
With --audit, also inspect the kernel axiom dependencies of declarations
loaded from the freshly validated build cache.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import time

from run_research_audit import LEAN_COMMIT, MATHLIB_REV, digest, revision

ROOT = Path(__file__).resolve().parents[1]
OPTIONS = re.compile(r"⟨`([\w.]+),\s*(true|false)⟩")


def auto_memory_mib(meminfo=Path('/proc/meminfo'),
                    cgroup=Path('/proc/self/cgroup'),
                    cgroup_root=Path('/sys/fs/cgroup')):
    """Estimate a Linux runner limit using host and cgroup v2 headroom.

    Leave at least 1 GiB and 20% of available memory outside Lean's limit.
    Lean's internal threshold is not a hard RSS cap; this cannot guarantee
    that a very large source file will fit.
    """
    match = re.search(r'^MemAvailable:\s+(\d+)\s+kB$', meminfo.read_text(), re.M)
    if match is None:
        raise ValueError('MemAvailable missing; specify --memory-mib explicitly')
    available = int(match.group(1)) * 1024
    if cgroup.is_file():
        for line in cgroup.read_text().splitlines():
            if line.startswith('0::'):
                group = cgroup_root / line[3:].lstrip('/')
                # Ancestors can impose a tighter limit than the current group.
                for path in [group, *group.parents]:
                    if path != cgroup_root and not path.is_relative_to(cgroup_root):
                        break
                    limit_file, current_file = path/'memory.max', path/'memory.current'
                    if limit_file.is_file() and current_file.is_file():
                        limit = limit_file.read_text().strip()
                        if limit != 'max':
                            current = int(current_file.read_text())
                            # Read-only Mathlib pages can fill a cgroup after cache
                            # extraction. Estimate reclaimable file cache without
                            # treating shmem or dirty/writeback pages as headroom.
                            stat_file = path/'memory.stat'
                            if stat_file.is_file():
                                stat = {key: int(value) for key, value in
                                        (line.split() for line in stat_file.read_text().splitlines())}
                                reclaimable = max(0, stat.get('active_file', 0) +
                                                  stat.get('inactive_file', 0) -
                                                  stat.get('file_dirty', 0) -
                                                  stat.get('file_writeback', 0))
                                current = max(0, current - reclaimable)
                            available = min(available, max(0, int(limit) - current))
                break
    mib = available // (1024 * 1024)
    limit = min(mib * 4 // 5, mib - 1024)
    if limit < 1024:
        raise ValueError(f'Only {mib} MiB available; insufficient headroom for automatic Lean limit')
    return limit


def audit_modules(modules, build, env, args):
    """Audit loaded declarations of validated modules; fail closed on missing coverage."""
    if not modules:
        return dict(status="not_run", reason="No validated FloatSpec modules")
    audit_dir = build/'kernel-audit'
    audit_dir.mkdir(exist_ok=True)
    audit_source = ROOT/'scripts/FloatSpecAudit.lean'
    audit_env = dict(env, LEAN_PATH=os.pathsep.join([str(audit_dir), env['LEAN_PATH']]))
    log_path = audit_dir/'audit.log'
    flags = ['lean', '-j', str(args.threads), '-M', str(args.memory_mib), '-DwarningAsError=true']
    source = audit_dir/'AuditLoaded.lean'
    source.write_text('import FloatSpecAudit\n' + ''.join('import '+m+'\n' for m in modules)
                      + '\n#auditFloatSpec\n')
    rc = 1
    start = time.monotonic()
    try:
        with log_path.open('w') as log:
            result = subprocess.run([*flags, f'--root={audit_source.parent}', '-o',
                                     str(audit_dir/'FloatSpecAudit.olean'), str(audit_source)],
                                    cwd=audit_dir, env=audit_env, stdout=log, stderr=subprocess.STDOUT,
                                    timeout=args.audit_timeout)
            rc = result.returncode
            if rc == 0:
                remaining = max(0.01, args.audit_timeout - (time.monotonic()-start))
                rc = subprocess.run([*flags, source.name], cwd=audit_dir, env=audit_env,
                                    stdout=log, stderr=subprocess.STDOUT, timeout=remaining).returncode
    except subprocess.TimeoutExpired:
        rc = 124
    text = log_path.read_text(errors='replace')
    rows = [json.loads(m) for m in re.findall(r'^FLOATSPEC MODULE: (.+)$', text, re.M)]
    covered = {row['module'] for row in rows}
    missing = sorted(set(modules)-covered)
    unexpected = sorted(covered-set(modules))
    expected_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
    bad = sorted({ax for row in rows for ax in row['axioms'] if ax not in expected_axioms})
    summary = re.findall(r'^FLOATSPEC AUDIT: (\d+) modules, (\d+) declarations, (\d+) theorems$', text, re.M)
    counts = [len(rows), sum(row['declarations'] for row in rows), sum(row['theorems'] for row in rows)]
    consistent = (len(summary) == 1 and list(map(int, summary[0])) == counts
                  and len(covered) == len(rows)
                  and all(row['unsafe'] == len(set(row.get('unsafe_names', [])))
                          == len(row.get('unsafe_names', [])) for row in rows))
    status = ('timeout' if rc == 124 else 'passed' if rc == 0 and not missing and not unexpected
              and not bad and consistent and not re.search(r'^.*:\d+:\d+: warning:', text, re.M) else 'failed')
    return dict(status=status, returncode=rc, seconds=round(time.monotonic()-start, 3),
                requested=modules, missing=missing, unexpected=unexpected, unexpected_axioms=bad,
                modules=rows, log=str(log_path), auditor_sha256=digest(audit_source.read_bytes()))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('source', 'mathlib', 'build'):
        p.add_argument('--'+key, type=Path, required=True)
    p.add_argument('--module', action='append', help='Build only this module and dependencies (repeatable)')
    p.add_argument('--timeout', type=int, default=900, help='Seconds per module')
    p.add_argument('--budget', type=int, help='Total build budget in seconds (excluding audit)')
    p.add_argument('--audit', action='store_true', help='Audit all successfully built modules, even after a partial build')
    p.add_argument('--audit-timeout', type=int, default=900, help='Seconds allowed for the kernel audit')
    p.add_argument('--threads', type=int, default=2)
    p.add_argument('--memory-mib', default='3000', help='Lean memory threshold in MiB, or auto on Linux')
    args = p.parse_args()
    try:
        args.memory_mib = auto_memory_mib() if args.memory_mib == 'auto' else int(args.memory_mib)
    except (OSError, ValueError) as exc:
        p.error(str(exc))
    print(f'RESOURCES threads={args.threads} memory_mib={args.memory_mib}', flush=True)
    if min(args.timeout, args.threads, args.memory_mib, args.audit_timeout,
           args.budget if args.budget is not None else 1) < 1:
        p.error('Positive resource limits required')
    src, mathlib, build = (getattr(args, name).resolve() for name in ('source', 'mathlib', 'build'))
    if build == src or build.is_relative_to(src):
        p.error('Use a build directory outside the FloatSpec source tree')
    manifest_bytes = (mathlib/'lake-manifest.json').read_bytes()
    manifest = json.loads(manifest_bytes)
    env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT/'lean-toolchain').read_text().strip())
    lean = subprocess.check_output(['lean', '--version'], cwd=ROOT, env=env, text=True).strip()
    if LEAN_COMMIT not in lean or revision(mathlib) != MATHLIB_REV:
        p.error('Unexpected Lean or Mathlib revision')
    libs, sources = [mathlib/'.lake/build/lib/lean'], [src, mathlib]
    for package in manifest['packages']:
        path = mathlib/manifest['packagesDir']/package['name']
        if revision(path) != package['rev']:
            p.error(f"Unexpected Mathlib dependency: {package['name']}")
        sources.append(path)
        lib = path/'.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(lib)
    if not (libs[0]/'Mathlib.olean').is_file():
        p.error('Missing Mathlib build cache')
    options = ['-D'+k+'='+v for k, v in OPTIONS.findall((src/'lakefile.lean').read_text())]
    if '-DwarningAsError=true' not in options:
        p.error('Expected strict upstream warningAsError setting')
    # Replace rather than append inherited paths; prevent accidental imports
    # from a different FloatSpec or Mathlib installation.
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, *libs]))
    env['LEAN_SRC_PATH'] = os.pathsep.join(map(str, sources))
    build.mkdir(parents=True, exist_ok=True)
    logs = build/'logs'
    logs.mkdir(exist_ok=True)
    config = dict(lean=lean, mathlib=MATHLIB_REV, manifest_sha256=digest(manifest_bytes),
                  options=options, source_toolchain=(src/'lean-toolchain').read_text().strip())
    state_file = build/'build-state.json'
    state = json.loads(state_file.read_text()) if state_file.exists() else {}
    entries = state.get('modules', {}) if state.get('config') == config else {}
    completed, visiting, failures = {}, set(), []
    deadline = None if args.budget is None else time.monotonic() + args.budget
    outcomes = {}

    def write_state():
        tmp = state_file.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(config=config, modules=entries), indent=2)+'\n')
        tmp.replace(state_file)

    def artifacts(dst):
        return sorted(f for f in dst.parent.glob(dst.stem+'.*') if f.is_file())

    def artifact_hashes(dst):
        return {str(f.relative_to(build)): digest(f.read_bytes()) for f in artifacts(dst)}

    def entry_fingerprint(entry):
        return digest(json.dumps([entry['signature'], entry['artifacts']], sort_keys=True).encode())

    def build_module(path):
        module = '.'.join(path.relative_to(src).with_suffix('').parts)
        if module in completed:
            return completed[module]
        if module in visiting:
            raise RuntimeError(f'Import cycle: {module}')
        visiting.add(module)
        deps_out = subprocess.check_output(['lean', '--src-deps', str(path.relative_to(src))],
                                           cwd=src, env=env, text=True, timeout=60)
        deps = sorted({Path(line).resolve() for line in deps_out.splitlines()
                       if Path(line).resolve().is_relative_to(src)})
        fingerprints = [build_module(dep) for dep in deps]
        visiting.remove(module)
        if None in fingerprints:
            print('BLOCKED', module, flush=True)
            completed[module] = None
            failures.append(module)
            outcomes[module] = "blocked"
            return None
        signature = digest(json.dumps([digest(path.read_bytes()), fingerprints, config], sort_keys=True).encode())
        dst = build/path.relative_to(src).with_suffix('.olean')
        dst.parent.mkdir(parents=True, exist_ok=True)
        old = entries.get(module, {})
        if dst.is_file() and old.get('signature') == signature and old.get('artifacts') == artifact_hashes(dst):
            print('CACHED', module, flush=True)
            completed[module] = entry_fingerprint(old)
            outcomes[module] = "cached"
            return completed[module]
        remaining = None if deadline is None else deadline - time.monotonic()
        if remaining is not None and remaining <= 0:
            print('NOT_RUN', module, flush=True)
            completed[module] = None
            failures.append(module)
            outcomes[module] = "not_run"
            return None
        for f in artifacts(dst):
            f.unlink()
        entries.pop(module, None)
        write_state()
        start = time.monotonic()
        print('BUILD', module, flush=True)
        try:
            with (logs/(module+'.log')).open('w') as f:
                rc = subprocess.run(['lean', '-j', str(args.threads), '-M', str(args.memory_mib),
                                     *options, '-o', str(dst), str(path.relative_to(src))],
                                    cwd=src, env=env, stdout=f, stderr=subprocess.STDOUT,
                                    timeout=args.timeout if remaining is None else min(args.timeout, remaining)).returncode
        except subprocess.TimeoutExpired:
            rc = 124
        elapsed = round(time.monotonic()-start, 3)
        # Lean's deprecated-import diagnostics may precede warningAsError.
        # Reject them rather than treating a zero exit status as warning-free.
        log = (logs/(module+'.log')).read_text(errors='replace')
        if rc == 0 and re.search(r'^.*:\d+:\d+: warning:', log, re.M):
            rc = 1
        print('RESULT', module, rc, elapsed, flush=True)
        if rc or not dst.is_file():
            for f in artifacts(dst):
                f.unlink()
            failures.append(module)
            completed[module] = None
            outcomes[module] = ("timeout" if rc == 124 else
                                "memory_limit" if "lean::memory_exception" in log and
                                "excessive memory consumption" in log else "failed")
        else:
            outcomes[module] = "built"
            entries[module] = dict(signature=signature, artifacts=artifact_hashes(dst), elapsed_seconds=elapsed)
            write_state()
            completed[module] = entry_fingerprint(entries[module])
        return completed[module]

    if args.module:
        targets = [src.joinpath(*name.split('.')).with_suffix('.lean') for name in args.module]
    else:
        targets = [src/'FloatSpec.lean', src/'FloatSpecRoles.lean', src/'FloatSpec/VersoExt.lean',
                   src/'FloatSpec/Linter.lean',
                   *sorted((src/'FloatSpec/Linter').rglob('*.lean')),
                   *sorted((src/'FloatSpec/src').rglob('*.lean')), src/'FloatSpec/src.lean']
    for path in targets:
        if not path.is_file() or not path.resolve().is_relative_to(src):
            p.error(f'Invalid source module: {path}')
        build_module(path)
    successful = sorted(k for k, v in completed.items() if v is not None)
    audit = None
    if args.audit:
        audit = audit_modules(successful, build, env, args)
    report = dict(successful=len(successful), failed_or_blocked=failures,
                  requested=len(targets), resolved_modules=len(completed),
                  target_successful=sum(completed.get('.'.join(path.relative_to(src).with_suffix('').parts))
                                        is not None for path in targets),
                  resources=dict(threads=args.threads, memory_mib=args.memory_mib),
                  outcomes=outcomes, audit=audit,
                  source_sha256={k: digest(src.joinpath(*k.split('.')).with_suffix('.lean').read_bytes())
                                 for k in completed})
    (build/'verification-report.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'source_sha256'}), flush=True)
    return int(bool(failures) or (args.audit and audit['status'] != 'passed'))


if __name__ == '__main__':
    raise SystemExit(main())
