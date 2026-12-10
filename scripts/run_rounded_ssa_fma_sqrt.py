#!/usr/bin/env python3
"""Fresh native rounded FMA/square-root audit, extending round 146.

Reproduce the division gate before checking the FMA/square-root projection. No previously locked source or extracted declaration is rewritten.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

from run_exact_matvec_composition import VERIFY, split_blocks, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_rounded_ssa_add_sub import combined_projection
from run_rounded_ssa_mul import hull_projection
from run_rounded_ssa_div import LOCK as DIV_LOCK, div_projection
from run_wire_refinement import ROOT, audit_log, digest

SOURCE = VERIFY / 'rounded-ssa-fma-sqrt'
LOCK = SOURCE / 'contracts.lock.json'
MODULE = 'NativeRoundedFmaSqrt'
PROJECTION = 'RoundedFmaSqrtExtraction'
TARGETS = ('signed_fma_real', 'fma_word_neighbors', 'fma_endpoint',
           'fma_hull_corners', 'affine_enclosed', 'fma_corners', 'fma_numerical',
           'signed_sqrt_real', 'sqrt_word_neighbors', 'sqrt_endpoint', 'sqrt_numerical')
PUBLIC = ('fma_endpoint', 'fma_hull_corners', 'fma_numerical', 'sqrt_endpoint', 'sqrt_numerical')
STAGE = ('rounded_ssa_fma_sqrt', SOURCE.name, PROJECTION, 'rounded_ssa',
         {MODULE: TARGETS}, tuple(MODULE + '.' + n for n in PUBLIC))
EXTRA = {'native_guards::rounded_ssa::fma_endpoint',
         'native_guards::rounded_ssa::{native_guards::rounded_ssa::BoundedWord}::fma',
         'native_guards::rounded_ssa::{native_guards::rounded_ssa::BoundedWord}::sqrt'}


def fma_sqrt_projection(original: str, combined: str) -> str:
    # The inherited gate checks every reviewed native declaration.
    division = div_projection(original, combined)
    hull = hull_projection(original, combined)
    prior = combined_projection(original, combined)
    header, blocks = split_blocks(combined)
    selected = {k: v for k, v in blocks.items() if k.split(']', 1)[0][5:] in EXTRA}
    old = split_blocks(division)[1].keys() | split_blocks(hull)[1].keys() | split_blocks(prior)[1].keys()
    if len(selected) != len(EXTRA) or selected.keys() & old:
        raise ValueError('incomplete or overlapping FMA/square-root extraction')
    header = header.replace('public import Aeneas', 'public import RoundedDivExtraction')
    return header + '\n' + '\n\n'.join(selected.values()) + '\n\nend native_guards\n'


def contracts(modules):
    observed = stage_contracts(modules, STAGE, DIV_LOCK)
    path = Path(__file__).resolve()
    observed['source_sha256'][str(path.relative_to(ROOT))] = digest(path.read_bytes())
    return observed


def audit_fma_sqrt(build, dependency, report, env, timeout, memory_mib, bootstrap=False):
    previous = json.loads((dependency / 'report.json').read_text(encoding='utf-8'))
    if previous.get('status') != 'passed' or previous.get('contract_fingerprints') != json.loads(DIV_LOCK.read_text()):
        raise ValueError('round 146 contract not reproduced')
    hull_dir = dependency / 'round145'
    hull = json.loads((hull_dir / 'report.json').read_text(encoding='utf-8'))
    earlier = hull_dir / 'round144'
    prior = json.loads((earlier / 'report.json').read_text(encoding='utf-8'))
    original = (earlier / 'original/NativeGuards.lean').read_text(encoding='utf-8')
    combined = (earlier / 'combined/NativeGuards.lean').read_text(encoding='utf-8')
    if digest(div_projection(original, combined).encode()) != previous['extraction']['projection_sha256']:
        raise ValueError('round 146 extraction projection changed')
    projection = fma_sqrt_projection(original, combined)
    report['dependency'] = {'round': 146, 'status': 'passed',
                            'lock_sha256': digest(DIV_LOCK.read_bytes()),
                            'target_theorems': previous['target_theorems']}
    report['versions'] = previous['versions']
    report['extraction'] = {'reviewed_blocks_unchanged': len(split_blocks(combined)[1]),
                            'projected_blocks': len(split_blocks(projection)[1]),
                            'projection_sha256': digest(projection.encode())}
    modules = {**prior['modules'], **hull['modules'], **previous['modules']}
    out = Path(report['output'])

    def audit_module(name, targets):
        path = build / (name + '.lean')
        source = path.read_text(encoding='utf-8')
        if name == PROJECTION:
            source = source.replace('module\n', 'module\nimport ResearchAudit\nimport NativeIntegrity\n', 1)
        else:
            source = 'import ResearchAudit\nimport NativeIntegrity\n' + source
        source += '\n#auditResearch [' + ', '.join(targets) + ']\n'
        source += ''.join('#print axioms ' + n + '\n' for n in targets)
        source += '#auditNativeContracts\n'
        path.write_text(source, encoding='utf-8')
        print(name, flush=True)
        log = out / (name + '.log')
        with log.open('w', encoding='utf-8') as fp:
            subprocess.run(['lean', '-j1', f'-M{memory_mib}', '-DwarningAsError=true',
                            f'--root={build}', '-o', name + '.olean', name + '.lean'],
                           cwd=build, env=env, stdout=fp, stderr=subprocess.STDOUT,
                           timeout=timeout, check=True)
        text = log.read_text(encoding='utf-8')
        modules[name] = audit_log(text, targets, name)
        report['modules'][name] = modules[name]
        return text

    (build / (PROJECTION + '.lean')).write_text(projection, encoding='utf-8')
    audit_module(PROJECTION, [])
    audit_targets(build, audit_module, SOURCE, STAGE[4], ['AxiomADResearch.' + n for n in STAGE[5]])
    observed = contracts(modules)
    check_lock(LOCK, observed, bootstrap)
    report['contract_fingerprints'] = observed
    report['target_theorems'] = len(TARGETS)
    report['public_theorem_extra_premises'] = 0
    report['status'] = 'passed'
    print('PASS: native rounded interval FMA and square root', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('output', 'aeneas', 'mathlib', 'nightly'):
        p.add_argument('--' + name, type=Path, required=True)
    p.add_argument('--aeneas-lean-lib', type=Path)
    p.add_argument('--timeout', type=int, default=600)
    p.add_argument('--memory-mib', type=int, default=8192)
    p.add_argument('--bootstrap-lock', action='store_true')
    args = p.parse_args()
    if min(args.timeout, args.memory_mib) <= 0:
        p.error('timeout and memory must be positive')
    if args.bootstrap_lock and LOCK.exists():
        p.error('refusing to overwrite an existing lock')
    out, aeneas, mathlib, nightly = (getattr(args, name).resolve() for name in
                                      ('output', 'aeneas', 'mathlib', 'nightly'))
    alib = (args.aeneas_lean_lib or aeneas / 'backends/lean/.lake/build/lib/lean').resolve()
    out.mkdir(parents=True, exist_ok=False)
    dependency = out / 'round146'
    build = out / 'build'
    build.mkdir()
    report = {'status': 'incomplete', 'scope': 'native rounded FMA and square-root enclosure and strict-positive domain',
              'whole_group_l4_promotions': 0, 'scoped_l4_promotions': 0,
              'modules': {}, 'output': str(out)}
    try:
        command = [sys.executable, str(ROOT / 'scripts/run_rounded_ssa_div.py'),
                   '--mathlib', str(mathlib), '--aeneas', str(aeneas), '--nightly', str(nightly),
                   '--aeneas-lean-lib', str(alib), '--output', str(dependency),
                   '--memory-mib', str(args.memory_mib), '--timeout', str(args.timeout)]
        print('Reproduce round 146 and all reviewed native declarations', flush=True)
        with (out / 'round146.log').open('w', encoding='utf-8') as fp:
            subprocess.run(command, cwd=ROOT, stdout=fp, stderr=subprocess.STDOUT, check=True)
        manifest = json.loads((mathlib / 'lake-manifest.json').read_text(encoding='utf-8'))
        libs = [build, dependency / 'build', dependency / 'round145/round144/build', alib, mathlib / '.lake/build/lib/lean']
        for package in manifest['packages']:
            lib = mathlib / manifest['packagesDir'] / package['name'] / '.lake/build/lib/lean'
            if lib.is_dir():
                libs.append(lib)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), CARGO_NET_OFFLINE='true')
        audit_fma_sqrt(build, dependency, report, env, args.timeout, args.memory_mib, args.bootstrap_lock)
    finally:
        (out / 'report.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
