#!/usr/bin/env python3
"""Permanent bounded rounded SSA exact-policy audit after fresh round 150.

The lock originates in the completed scalar-integration-05 kernel audit.
This runner never creates/updates locks or promotes registry entries. It
compiles the locked winning modules anew against a fresh native dependency
chain, not archived .oleans or proof-batch success flags.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path('research/verification/rounded-ssa-policy')
LOCK = SOURCE / 'contracts.lock.json'
SCOPE = SOURCE / 'scope.json'
ALLOWED_AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}
# One explicitly reviewed tooling-only migration from the original lock.
# The old proof/specification inventory must remain byte-identical after
# restoring these two hashes. No later lock revision receives this exception.
LEGACY_LOCK_SHA256 = '1cfb3597f316bd61529a775e247f769187ad1e4fc062f47c8cf961d1003070a7'
TOOLING_PATHS = ('scripts/run_rounded_ssa_policy.py', 'scripts/test_rounded_ssa_policy.py')
EXTERNAL_IMPORTS = {'Aeneas.Std.WP', 'NativeBinary64Cells', 'NativeRoundedClassical', 'NativeRoundedReverse'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode()


def write(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')


def instrument(source, targets):
    return (b'import ResearchAudit\nimport NativeIntegrity\n' + source
            + b'\n#auditResearch [' + ', '.join(targets).encode() + b']\n'
            + b''.join(('#print axioms ' + n + '\n').encode() for n in targets)
            + b'#auditNativeContracts\n')


def dependency_closure(modules, pid):
    seen, pending = set(), list(modules[pid]['depends_on'])
    while pending:
        dep = pending.pop()
        require(dep in modules and dep != pid, 'invalid dependency: ' + dep)
        if dep not in seen:
            seen.add(dep)
            pending.extend(modules[dep]['depends_on'])
    return seen


def check_inputs(root=ROOT):
    """Validate complete module inventory, locked bytes and import DAG."""
    lock, scope = read(root / LOCK), read(root / SCOPE)
    require(lock['schema_version'] == scope['schema_version'] == 1, 'unknown schema')
    require(lock['scope'] == scope['proposed_path_id'] == 'bounded_rounded_ssa_exact_policy_words', 'scope mismatch')
    require(scope['status'] == 'pending_standard_native_audit' and not scope['whole_group_l4']
            and not scope['whole_library_l4'] and not scope['total_finite_admission'], 'invalid scope promotion')
    modules, order = lock['modules'], lock['order']
    require(len(order) == len(set(order)) == len(modules) == 90 and set(order) == set(modules), 'module inventory mismatch')
    by_module = {m['module']: pid for pid, m in modules.items()}
    require(len(by_module) == 90 and all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', n) for n in by_module), 'invalid module names')
    require({p.name for p in (root / SOURCE).glob('*.lean')} == {n + '.lean' for n in by_module}, 'source inventory mismatch')
    expected_paths = {str(SOURCE / (n + '.lean')) for n in by_module} | {
        str(SCOPE), 'scripts/run_rounded_ssa_policy.py', 'scripts/test_rounded_ssa_policy.py'}
    require(set(lock['source_sha256']) == expected_paths, 'source hash inventory mismatch')
    for name, value in lock['source_sha256'].items():
        path = root / name
        require(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == value, 'locked source changed: ' + name)
    dep = lock['dependency']
    require(dep['path'] == 'research/verification/rounded-ssa-classical/contracts.lock.json'
            and dep['runner'] == 'scripts/run_rounded_ssa_classical.py', 'invalid dependency path')
    for name, value in ((dep['path'], dep['sha256']), (dep['runner'], dep['runner_sha256'])):
        require(sha((root / name).read_bytes()) == value, 'classical dependency changed: ' + name)
    classical = read(root / dep['path'])
    require(len(classical['contracts']) == dep['target_theorems'] == 38, 'classical theorem inventory changed')
    # The historical lock binds the whole classical native proof/source chain.
    # It is reproduced by the fresh round 150 CLI, not updated by this stage.
    contracts, seen, local_records, distinct = {}, set(), 0, set()
    for pid in order:
        m = modules[pid]
        require(len(m['depends_on']) == len(set(m['depends_on'])) and set(m['depends_on']) <= seen, 'non-topological dependency: ' + pid)
        seen.add(pid)
        names = m['theorem_type_sha256']
        require(len(names) == 1 and not (set(names) & set(contracts)), 'duplicate or missing registered theorem: ' + pid)
        require(set(names) == set(m['axioms']) == set(m['registered_premises']) and set(names) <= set(m['declaration_sha256']), 'theorem audit inventory: ' + pid)
        require(all(set(a) <= ALLOWED_AXIOMS for a in m['axioms'].values()), 'unapproved axioms: ' + pid)
        require(len(m['declaration_sha256']) == m['declarations'], 'declaration inventory: ' + pid)
        local_records += m['declarations']
        distinct.update(m['declaration_sha256'])
        contracts.update(names)
        path = root / SOURCE / (m['module'] + '.lean')
        source = path.read_bytes()
        require(sha(source) == m['source_sha256'] and sha(instrument(source, names)) == m['audited_source_sha256'], 'module source mismatch: ' + pid)
        deps = dependency_closure(modules, pid)
        imports = re.findall(r'^import (\S+)', source.decode(), re.M)
        require(all(i in EXTERNAL_IMPORTS or (i in by_module and by_module[i] in deps) for i in imports), 'unlocked import: ' + pid)
    require(contracts == lock['contracts'] and len(contracts) == 90, 'locked theorem inventory mismatch')
    require(local_records == lock['declaration_records'] and len(distinct) == lock['distinct_declaration_names'], 'locked declaration inventory mismatch')
    require(set(scope['theorems']) == set(scope['public_contracts']) <= set(contracts), 'public theorem inventory mismatch')
    require(set(scope['additional_error_theorems']) <= set(classical['contracts']), 'missing classical error contracts')
    require(all(set(group) <= set(modules) for group in scope['closure_groups'].values()), 'missing closure group')
    return lock, scope


def compare_base(base, root=ROOT):
    """Protect the lock; permit only the reviewed initial tooling repair."""
    path = str(LOCK)
    names = subprocess.check_output(['git', 'ls-tree', '--name-only', base, '--', path], cwd=root, text=True).splitlines()
    if path in names:
        previous = subprocess.check_output(['git', 'show', base + ':' + path], cwd=root)
        current = (root / LOCK).read_bytes()
        if previous == current:
            return
        require(sha(previous) == LEGACY_LOCK_SHA256, 'established rounded SSA policy lock changed')
        old, new = json.loads(previous), json.loads(current)
        for name in TOOLING_PATHS:
            require(new['source_sha256'].get(name) == sha((root / name).read_bytes())
                    and new['source_sha256'][name] != old['source_sha256'][name], 'invalid tooling lock migration: ' + name)
            new['source_sha256'][name] = old['source_sha256'][name]
        require((json.dumps(new, sort_keys=True, indent=2, ensure_ascii=False) + '\n').encode() == previous,
                'established rounded SSA policy lock changed outside tooling hashes')


def audit_log(text, expected, public_contracts):
    """Require exact audited kernel statements and declaration fingerprints."""
    summary = re.findall(r'^RESEARCH AUDIT: (\d+) declarations, (\d+) theorems, (\d+) unsafe declarations$', text, re.M)
    require(len(summary) == 1, 'missing or duplicate kernel audit')
    count, theorems, unsafe = map(int, summary[0])
    require((count, theorems, unsafe) == (expected['declarations'], expected['local_theorems'], 0), 'kernel audit count mismatch')
    rows = [json.loads(l.removeprefix('NATIVE DECL: ')) for l in text.splitlines() if l.startswith('NATIVE DECL: ')]
    by_name = {r['name']: r for r in rows}
    require(len(rows) == len(by_name) == count and sum(r['kind'] == 'theorem' for r in rows) == theorems, 'incomplete declaration inventory')
    require(all(not r['unsafe'] and not r['partial'] and r['kind'] in {'theorem', 'definition'} for r in rows), 'unsafe, partial or axiomatic declaration')
    fingerprints = {n: sha(canonical(r)) for n, r in by_name.items()}
    require(fingerprints == expected['declaration_sha256'], 'kernel declaration fingerprint changed')
    require('depends on unexpected axioms' not in text, 'unexpected local axiom')
    premise_rows = [json.loads(l.removeprefix('PREMISES: ')) for l in text.splitlines() if l.startswith('PREMISES: ')]
    registered = [r for r in premise_rows if r['registered']]
    require(len(registered) == len(expected['theorem_type_sha256']) and {r['theorem']: r['premises'] for r in registered} == expected['registered_premises'], 'registered premise audit mismatch')
    for n, digest in expected['theorem_type_sha256'].items():
        r = by_name[n]
        require(r['kind'] == 'theorem' and sha(json.dumps({k: r[k] for k in ('levels', 'type')}, sort_keys=True).encode()) == digest, 'theorem type changed: ' + n)
        reports = re.findall(r"^'" + re.escape(n) + r"' depends on axioms: \[([^\]]*)\]$", text, re.M)
        empty = text.splitlines().count(f"'{n}' does not depend on any axioms")
        require(len(reports) + empty == 1, 'missing/duplicate axiom report: ' + n)
        axioms = sorted(a.strip() for a in reports[0].split(',') if a.strip()) if reports else []
        require(axioms == expected['axioms'][n] and set(axioms) <= ALLOWED_AXIOMS, 'axiom set changed: ' + n)
        if n in public_contracts:
            typ = r['type']
            for binder in ('AxiomADResearch.NativeRoundedForward.Inputs', 'AxiomADResearch.NativeRoundedForward.Code'):
                require(typ[0] == 'forall' and typ[2][0] == 'const' and typ[2][1] == '`' + binder, 'unexpected public binder: ' + n)
                typ = typ[3]
            require(typ[0] != 'forall' and not expected['registered_premises'][n], 'additional public premise: ' + n)
            require(set(public_contracts[n]) <= set(r['type_references']), 'missing public specification reference: ' + n)
    return fingerprints


def verify_classical(root, directory, lock):
    dep = lock['dependency']
    report = read(directory / 'report.json')
    require(report.get('status') == 'passed' and report.get('contract_fingerprints') == read(root / dep['path']), 'fresh classical lock not reproduced')
    require(report.get('target_theorems') == dep['target_theorems'] and report.get('public_theorem_extra_premises') == 0, 'classical audit incomplete')
    require(report.get('versions') == dep['versions'] and report.get('extraction') == dep['extraction'], 'native extraction or pinned toolchain changed')
    return report


def native_libraries(classical, mathlib, aeneas_lib):
    """Use exactly round 150's build chain, excluding ambient LEAN_PATH."""
    # Round 145 compiles into its nested round144/build, not a separate
    # round145/build. Require the actual output rather than an empty directory.
    libs, directory = [classical / 'build'], classical
    for n in range(149, 143, -1):
        directory = directory / ('round' + str(n))
        if n != 145:
            libs.append(directory / 'build')
    native = tuple(libs)
    required = {
        native[0]: ('NativeRoundedClassical',),
        native[1]: ('NativeRoundedForward', 'NativeRoundedReverse'),
        native[2]: ('NativeRoundedLocal',),
        native[3]: ('NativeRoundedFmaSqrt',),
        native[4]: ('NativeRoundedDiv',),
        native[5]: ('NativeRoundedAddSub', 'NativeRoundedMul', 'RoundedHullExtraction',
                    'NativeBinary64Cells', 'ResearchAudit', 'NativeIntegrity'),
    }
    for path, modules in required.items():
        require(path.is_dir(), 'missing fresh native library directory: ' + str(path))
        for module in modules:
            compiled = path / (module + '.olean')
            require(compiled.is_file(), 'missing fresh native compiled module: ' + str(compiled))
    manifest = read(mathlib / 'lake-manifest.json')
    libs.extend([aeneas_lib, mathlib / '.lake/build/lib/lean'])
    for pkg in manifest['packages']:
        lib = mathlib / manifest['packagesDir'] / pkg['name'] / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(lib)
    for path in libs:
        require(path.is_dir(), 'missing library directory: ' + str(path))
    return libs


def run(args, root=ROOT):
    lock, scope = check_inputs(root)
    out = args.output.resolve()
    classical = args.classical_output.resolve() if args.classical_output else out / 'round150'
    require(not out.exists() and not classical.exists() and classical != out and classical not in out.parents, 'output directories must be fresh')
    out.mkdir(parents=True, exist_ok=False)
    report = {'schema_version': 1, 'status': 'incomplete', 'scope': lock['scope'], 'certification': 'candidate_pending_registry_review',
              'whole_group_l4_promotions': 0, 'whole_library_l4': False, 'lock_sha256': sha((root / LOCK).read_bytes()),
              'scope_sha256': sha((root / SCOPE).read_bytes()), 'modules': {}, 'commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip()}
    stage = 'setup'
    try:
        aeneas, mathlib, nightly = (getattr(args, n).resolve() for n in ('aeneas', 'mathlib', 'nightly'))
        alib = (args.aeneas_lean_lib or aeneas / 'backends/lean/.lake/build/lib/lean').resolve()
        command = [sys.executable, str(root / lock['dependency']['runner']), '--output', str(classical),
                   '--aeneas', str(aeneas), '--mathlib', str(mathlib), '--nightly', str(nightly), '--aeneas-lean-lib', str(alib),
                   '--memory-mib', str(args.memory_mib), '--timeout', str(args.timeout)]
        stage = 'classical_replay'
        with (out / 'round150.log').open('w', encoding='utf-8') as fp:
            subprocess.run(command, cwd=root, stdout=fp, stderr=subprocess.STDOUT, check=True)
        stage = 'classical_lock'
        support = verify_classical(root, classical, lock)
        report['dependency'] = {'round': 150, 'report_sha256': sha((classical / 'report.json').read_bytes()),
                                'lock_sha256': lock['dependency']['sha256'], 'target_theorems': support['target_theorems']}
        report['versions'], report['extraction'] = support['versions'], support['extraction']
        stage = 'native_libraries'
        libs = native_libraries(classical, mathlib, alib)
        report['library_paths'] = [str(p) for p in libs]
        builds = {}
        for pid in lock['order']:
            stage = 'module_setup:' + pid
            m = lock['modules'][pid]
            build = out / 'build' / m['module']
            build.mkdir(parents=True, exist_ok=False)
            source = (root / SOURCE / (m['module'] + '.lean')).read_bytes()
            audited = instrument(source, m['theorem_type_sha256'])
            require(sha(audited) == m['audited_source_sha256'], 'audited source changed: ' + pid)
            name = m['module'] + '.lean'
            (build / name).write_bytes(audited)
            deps = dependency_closure(lock['modules'], pid)
            dependency_dirs = [builds[d] for d in lock['order'] if d in deps]
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *dependency_dirs, *libs])), CARGO_NET_OFFLINE='true')
            log = out / (m['module'] + '.log')
            print('Audit', pid, flush=True)
            stage = 'module_compile:' + pid
            with log.open('w', encoding='utf-8') as fp:
                subprocess.run(['lean', '-j1', f'-M{args.memory_mib}', '-DwarningAsError=true', f'--root={build}',
                                '-o', m['module'] + '.olean', name], cwd=build, env=env, stdout=fp, stderr=subprocess.STDOUT,
                               timeout=args.timeout, check=True)
            stage = 'module_audit:' + pid
            audit_log(log.read_text(encoding='utf-8'), m, scope['public_contracts'])
            require((build / (m['module'] + '.olean')).is_file(), 'missing compiled module: ' + pid)
            builds[pid] = build
            report['modules'][pid] = {'status': 'passed', 'module': m['module'], 'source_sha256': m['source_sha256'],
                                      'theorem_type_sha256': m['theorem_type_sha256'], 'declaration_sha256': m['declaration_sha256'],
                                      'log_sha256': sha(log.read_bytes())}
        # Revalidate inputs after the full run so no mid-run source drift is accepted.
        stage = 'final_lock'
        require(check_inputs(root) == (lock, scope), 'locked inputs changed during audit')
        report['target_theorems'] = len(lock['contracts'])
        report['public_theorem_extra_premises'] = 0
        report['declaration_records'] = lock['declaration_records']
        report['status'] = 'passed'
        print('PASS: 90 permanent rounded SSA policy contracts; registry review still required', flush=True)
    except Exception as exc:
        report['failure'] = {'stage': stage, 'type': type(exc).__name__, 'message': str(exc)}
        raise
    finally:
        write(out / 'report.json', report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--compare-base')
    for n in ('output', 'classical-output', 'aeneas', 'mathlib', 'nightly', 'aeneas-lean-lib'):
        parser.add_argument('--' + n, type=Path)
    parser.add_argument('--timeout', type=int, default=600)
    parser.add_argument('--memory-mib', type=int, default=12288)
    args = parser.parse_args()
    if args.compare_base:
        compare_base(args.compare_base)
    if args.check_only or args.compare_base:
        check_inputs()
        print('PASS: locked scalar SSA policy source, dependency and scope inventory')
        return
    if not all(getattr(args, n) for n in ('output', 'aeneas', 'mathlib', 'nightly')) or min(args.timeout, args.memory_mib) <= 0:
        parser.error('fresh audit requires output, Aeneas, Mathlib, nightly and positive limits')
    run(args)


if __name__ == '__main__':
    main()
