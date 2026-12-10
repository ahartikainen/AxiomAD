#!/usr/bin/env python3
"""Audit the native binary64 endpoint projection with a small Lean import graph.

Every selected declaration is copied verbatim from fresh extraction; only
its import is narrowed. No numerical enclosure or rounded AD claim is made.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from run_exact_matvec_composition import RUST, VERIFY, split_blocks, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_rounded_ssa import INTERVAL_LOCK, MATRIX, INTERVAL, snapshots
from run_exact_ssa_extended import MODULES
from run_research_audit import MATHLIB_REV, revision
from run_wire_refinement import (
    ROOT, LEAN_PIN, AENEAS_PIN, CHARON_PIN, NIGHTLY_PIN, audit_log, digest,
)

STAGE = ('rounded_ssa_endpoints', 'rounded-ssa-endpoints',
         'RoundedEndpointExtraction', 'rounded_ssa', {
    'RoundedWordOrder': (
        'sign_mask_nat', 'sign_mask', 'magnitude_mask', 'order_key_nat',
        'order_key_sound', 'order_key_strict', 'min_rank', 'max_rank',
        'down_none', 'up_none', 'down_adjacent', 'up_adjacent'),
    'NativeRoundedEndpointProof': (
        'sign_result', 'key_spec', 'min_spec', 'max_spec', 'finite_guard',
        'finite_spec', 'down_spec', 'up_spec', 'down_complete', 'up_complete'),
}, ('NativeRoundedEndpointProof.down_complete', 'NativeRoundedEndpointProof.up_complete'))
SOURCE = VERIFY / STAGE[1]
PREFIX = 'native_guards::'
ROUNDED = PREFIX + 'rounded_ssa::'
SELECTED = {PREFIX + 'negate_word', PREFIX + 'finite_word', *(
    ROUNDED + name for name in ('SIGN', 'order_key', 'min_word', 'max_word',
                               'finite', 'down', 'up', 'BoundedWord')),
    *(ROUNDED + '{' + ROUNDED + 'BoundedWord}::' + name
      for name in ('point', 'bounds', 'contains_zero', 'positive', 'neg'))}


def project(combined):
    header, blocks = split_blocks(combined)
    selected = {k: v for k, v in blocks.items() if k.split(']', 1)[0][5:] in SELECTED}
    if {k.split(']', 1)[0][5:] for k in selected} != SELECTED or len(selected) != len(SELECTED):
        raise ValueError('incomplete or duplicate endpoint extraction')
    if header.count('public import Aeneas\n') != 1:
        raise ValueError('unexpected generated import header')
    return (header.replace('public import Aeneas\n', 'public import Aeneas.Std.Scalar\n')
            + '\n' + '\n\n'.join(selected.values()) + '\n\nend native_guards\n')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--aeneas', type=Path, required=True)
    p.add_argument('--mathlib', type=Path, required=True)
    p.add_argument('--aeneas-lean-lib', type=Path,
                   help='Compiled pinned Aeneas library (offline archive layout)')
    p.add_argument('--nightly', type=Path, required=True)
    p.add_argument('--timeout', type=int, default=600)
    p.add_argument('--memory-mib', type=int, default=8192)
    p.add_argument('--bootstrap-lock', action='store_true')
    args = p.parse_args()
    if min(args.timeout, args.memory_mib) <= 0:
        p.error('timeout and memory must be positive')
    out, aeneas, nightly = (getattr(args, name).resolve() for name in ('output', 'aeneas', 'nightly'))
    alib = (args.aeneas_lean_lib or aeneas / 'backends/lean/.lake/build/lib/lean').resolve()
    if not (alib / 'Aeneas/Std/Scalar.olean').is_file():
        raise ValueError('compiled Aeneas scalar library unavailable')
    out.mkdir(parents=True, exist_ok=False)
    build = out / 'build'
    build.mkdir()
    mathlib = args.mathlib.resolve()
    if revision(mathlib) != MATHLIB_REV:
        raise ValueError('unexpected Mathlib revision')
    manifest = json.loads((mathlib / 'lake-manifest.json').read_text(encoding='utf-8'))
    libraries = [build, alib, mathlib / '.lake/build/lib/lean']
    for package in manifest['packages']:
        path = mathlib / manifest['packagesDir'] / package['name']
        if revision(path) != package['rev']:
            raise ValueError('unexpected Mathlib package revision: ' + package['name'])
        lib = path / '.lake/build/lib/lean'
        if lib.is_dir():
            libraries.append(lib)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)), CARGO_NET_OFFLINE='true')
    renv = dict(env, PATH=str(nightly / 'bin') + os.pathsep + env['PATH'],
                LD_LIBRARY_PATH=os.pathsep.join(filter(None, (str(nightly / 'lib'), env.get('LD_LIBRARY_PATH')))),
                CHARON_TOOLCHAIN_IS_IN_PATH='1')
    report = {'status': 'incomplete', 'scope': 'raw finite binary64 endpoint ordering and adjacency',
              'whole_group_l4_promotions': 0, 'scoped_l4_promotions': 0,
              'versions': {'mathlib': MATHLIB_REV}, 'modules': {}}

    def run(command, label, cwd=build, run_env=env):
        print(label, flush=True)
        log = out / (label + '.log')
        with log.open('w', encoding='utf-8') as fp:
            r = subprocess.run(list(map(str, command)), cwd=cwd, env=run_env,
                               stdout=fp, stderr=subprocess.STDOUT, timeout=args.timeout)
        if r.returncode:
            raise ValueError(f'command failed: {label}; see {log}')
        return log.read_text(encoding='utf-8')

    def extract(cwd, label):
        run([aeneas / 'charon', 'rustc', '--preset', 'aeneas', '--dest', cwd,
             '--error-on-warnings', '--', '--crate-type=lib', '--edition=2021', 'native_guards.rs'],
            label + '-charon', cwd, renv)
        run([aeneas / 'aeneas', '-backend', 'lean', '-abort-on-error', '-warnings-as-errors',
             '-dest', cwd, cwd / 'native_guards.llbc'], label + '-aeneas', cwd)
        return (cwd / 'NativeGuards.lean').read_text(encoding='utf-8')

    def compile_lean(name):
        return run(['lean', '-j1', f'-M{args.memory_mib}', '-DwarningAsError=true',
                    f'--root={build}', '-o', name + '.olean', name + '.lean'], name)

    def audit_module(name, targets):
        path = build / (name + '.lean')
        source = path.read_text(encoding='utf-8')
        if name == STAGE[2]:
            source = source.replace('public import Aeneas.Std.Scalar\n',
                                    'public import Aeneas.Std.Scalar\npublic import ResearchAudit\npublic import NativeIntegrity\n', 1)
        else:
            source = 'import ResearchAudit\nimport NativeIntegrity\n' + source
        source += '\n#auditResearch [' + ', '.join(targets) + ']\n'
        source += ''.join('#print axioms ' + n + '\n' for n in targets)
        source += '#auditNativeContracts\n'
        path.write_text(source, encoding='utf-8')
        text = compile_lean(name)
        report['modules'][name] = audit_log(text, targets, name)
        return text

    try:
        for command, label, pin, e in (
            (['lean', '--version'], 'lean-version', LEAN_PIN, env),
            ([aeneas / 'aeneas', '-version'], 'aeneas-version', AENEAS_PIN, env),
            ([aeneas / 'charon', 'version'], 'charon-version', CHARON_PIN, renv),
            ([nightly / 'bin/rustc', '--version'], 'rustc-version', NIGHTLY_PIN, renv),
        ):
            version = run(command, label, run_env=e).strip()
            if pin not in version:
                raise ValueError(f'unexpected {label}: {version}')
            report['versions'][label] = version
        original_dir = out / 'original'
        original_dir.mkdir()
        shutil.copyfile(RUST / 'native_guards.rs', original_dir / 'native_guards.rs')
        original = extract(original_dir, 'guard')
        extension = out / 'combined'
        extension.mkdir()
        native = (*MODULES, MATRIX[3], 'wide_rounded_arithmetic', INTERVAL[3])
        lib = (RUST / 'lib.rs').read_text(encoding='utf-8')
        for name in native:
            if lib.count(f'pub mod {name};') != 1:
                raise ValueError('missing public module: ' + name)
            shutil.copyfile(RUST / (name + '.rs'), extension / (name + '.rs'))
        (extension / 'native_guards.rs').write_text(
            (RUST / 'native_guards.rs').read_text(encoding='utf-8') + '\nextern crate self as native_guards;\n' +
            ''.join(f'pub mod {name};\n' for name in native), encoding='utf-8')
        combined = extract(extension, 'combined')
        reviewed = snapshots(original, combined, True)
        projection = project(combined)
        if projection != (SOURCE / (STAGE[2] + '.lean')).read_text(encoding='utf-8'):
            raise ValueError('fresh endpoint projection changed')
        report['extraction'] = {'reviewed_blocks_unchanged': len(split_blocks(combined)[1]),
                                'projected_blocks': len(SELECTED),
                                'projection_sha256': digest(projection.encode()),
                                'prior_snapshot_count': len(reviewed)}
        for name in ('ResearchAudit', 'NativeIntegrity'):
            shutil.copyfile(ROOT / 'scripts' / (name + '.lean'), build / (name + '.lean'))
            compile_lean(name)
        (build / (STAGE[2] + '.lean')).write_text(projection, encoding='utf-8')
        audit_module(STAGE[2], [])
        audit_targets(build, audit_module, SOURCE, STAGE[4], ['AxiomADResearch.' + n for n in STAGE[5]])
        observed = stage_contracts(report['modules'], STAGE, INTERVAL_LOCK)
        # Bind the runner too. Inherited source hashes are not a claim that the
        # previous large interval proof graph was recompiled in this run.
        for path in (Path(__file__).resolve(), RUST / 'native_guards.rs'):
            observed['source_sha256'][str(path.relative_to(ROOT))] = digest(path.read_bytes())
        check_lock(SOURCE / 'contracts.lock.json', observed, args.bootstrap_lock)
        report['contract_fingerprints'] = observed
        report['target_theorems'] = sum(map(len, STAGE[4].values()))
        report['status'] = 'passed'
        print('PASS: native finite binary64 endpoint refinement', flush=True)
    finally:
        (out / 'report.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
