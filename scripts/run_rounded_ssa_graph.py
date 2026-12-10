#!/usr/bin/env python3
"""Fresh native rounded SSA graph audit, extending round 148.

Reproduce the local-jet and arithmetic locks before projecting the unmodified
native traversal, auditing its forward and reverse proofs, and checking the
new graph lock. No earlier proof or extraction snapshot is rewritten.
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
from run_rounded_ssa_local import LOCK as LOCAL_LOCK, local_projection
from run_wire_refinement import ROOT, audit_log, digest

SOURCE = VERIFY / 'rounded-ssa-graph'
LOCK = SOURCE / 'contracts.lock.json'
PROJECTION = 'RoundedGraphExtraction'
TARGETS = {
    'NativeRoundedForward': (
        'matches_append', 'matches_set', 'point_matches', 'input_spec', 'forward_step',
        'cap_value', 'cap_bound', 'forward_nodes_spec', 'forward_spec', 'public_forward',
        'reference_prefix_stable', 'reference_input', 'reference_instruction',
        'edge_targets', 'saved_edges_earlier',
    ),
    'NativeRoundedReverse': (
        'vec_read', 'vec_write', 'initial_loop_spec', 'initial_spec', 'accumulate_spec',
        'reverse_node_spec', 'reverse_loop_spec', 'reverse_spec', 'public_ad',
    ),
}
PUBLIC = ('NativeRoundedForward.input_spec', 'NativeRoundedForward.forward_spec',
          'NativeRoundedForward.public_forward', 'NativeRoundedReverse.initial_spec',
          'NativeRoundedReverse.public_ad')
STAGE = ('rounded_ssa_graph', SOURCE.name, PROJECTION, 'rounded_ssa', TARGETS, PUBLIC)
EXTRA = {'/-- [native_guards::exact_matvec::ActiveWord]',
         '/-- [native_guards::exact_ssa::MAX_NODES]'}
EXTRA |= {'/-- [native_guards::rounded_ssa::' + name + ']:' for name in (
    'input_trace', 'forward_nodes', 'forward', 'rounded_ssa_forward', 'initial_adj',
    'accumulate', 'reverse_node', 'reverse', 'rounded_ssa_ad')}
EXTRA |= {'/-- [native_guards::rounded_ssa::' + name + ']: ' + loop for name in (
    'input_trace', 'forward_nodes', 'initial_adj', 'reverse')
    for loop in ('loop body 0:', 'loop 0:')}


def graph_projection(original: str, combined: str) -> str:
    # The inherited gate compares every reviewed declaration body, including
    # all loop bodies, not just the local instruction dispatcher.
    prior = local_projection(original, combined)
    header, blocks = split_blocks(combined)
    selected = {k: v for k, v in blocks.items() if k in EXTRA}
    if selected.keys() != EXTRA or selected.keys() & split_blocks(prior)[1].keys():
        raise ValueError('incomplete or overlapping graph extraction')
    header = header.replace('public import Aeneas', 'public import RoundedLocalExtraction')
    return header + '\n' + '\n\n'.join(selected.values()) + '\n\nend native_guards\n'


def contracts(modules):
    observed = stage_contracts(modules, STAGE, LOCAL_LOCK)
    path = Path(__file__).resolve()
    observed['source_sha256'][str(path.relative_to(ROOT))] = digest(path.read_bytes())
    return observed


def audit_graph(build, dependency, arithmetic, report, env, timeout, memory_mib, bootstrap=False):
    previous = json.loads((dependency / 'report.json').read_text(encoding='utf-8'))
    if previous.get('status') != 'passed' or previous.get('contract_fingerprints') != json.loads(LOCAL_LOCK.read_text()):
        raise ValueError('round 148 contract not reproduced')
    # The official CLI always produces these dependencies in a fresh output
    # directory. Keeping this helper separate also permits focused local QA.
    div_dir = arithmetic / 'round146'
    hull_dir = div_dir / 'round145'
    base_dir = hull_dir / 'round144'
    originals = (base_dir / 'original/NativeGuards.lean').read_text(encoding='utf-8')
    combined = (base_dir / 'combined/NativeGuards.lean').read_text(encoding='utf-8')
    if digest(local_projection(originals, combined).encode()) != previous['extraction']['projection_sha256']:
        raise ValueError('round 148 extraction projection changed')
    projection = graph_projection(originals, combined)
    report['dependency'] = {'round': 148, 'status': 'passed',
                            'lock_sha256': digest(LOCAL_LOCK.read_bytes()),
                            'target_theorems': previous['target_theorems']}
    report['versions'] = previous['versions']
    report['extraction'] = {'reviewed_blocks_unchanged': len(split_blocks(combined)[1]),
                            'projected_blocks': len(split_blocks(projection)[1]),
                            'projection_sha256': digest(projection.encode())}
    modules = {}
    for directory in (base_dir, hull_dir, div_dir, arithmetic, dependency):
        dep = json.loads((directory / 'report.json').read_text(encoding='utf-8'))
        if dep.get('status') != 'passed':
            raise ValueError('dependency audit failed: ' + str(directory))
        modules.update(dep['modules'])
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
    audit_targets(build, audit_module, SOURCE, TARGETS, ['AxiomADResearch.' + n for n in PUBLIC])
    observed = contracts(modules)
    check_lock(LOCK, observed, bootstrap)
    report['contract_fingerprints'] = observed
    report['target_theorems'] = sum(map(len, TARGETS.values()))
    report['public_theorem_extra_premises'] = 0
    report['status'] = 'passed'
    print('PASS: native rounded forward and reverse SSA graph enclosures', flush=True)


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
    dependency = out / 'round148'
    arithmetic = dependency / 'round147'
    build = out / 'build'
    build.mkdir()
    report = {'status': 'incomplete', 'scope': 'successful native rounded SSA graph enclosures',
              'whole_group_l4_promotions': 0, 'scoped_l4_promotions': 0,
              'modules': {}, 'output': str(out)}
    try:
        command = [sys.executable, str(ROOT / 'scripts/run_rounded_ssa_local.py'),
                   '--mathlib', str(mathlib), '--aeneas', str(aeneas), '--nightly', str(nightly),
                   '--aeneas-lean-lib', str(alib), '--output', str(dependency),
                   '--memory-mib', str(args.memory_mib), '--timeout', str(args.timeout)]
        print('Reproduce round 148 and all reviewed native declarations', flush=True)
        with (out / 'round148.log').open('w', encoding='utf-8') as fp:
            subprocess.run(command, cwd=ROOT, stdout=fp, stderr=subprocess.STDOUT, check=True)
        manifest = json.loads((mathlib / 'lake-manifest.json').read_text(encoding='utf-8'))
        libs = [build, dependency / 'build', arithmetic / 'build', arithmetic / 'round146/build',
                arithmetic / 'round146/round145/build', arithmetic / 'round146/round145/round144/build',
                alib, mathlib / '.lake/build/lib/lean']
        for package in manifest['packages']:
            lib = mathlib / manifest['packagesDir'] / package['name'] / '.lake/build/lib/lean'
            if lib.is_dir():
                libs.append(lib)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), CARGO_NET_OFFLINE='true')
        audit_graph(build, dependency, arithmetic, report, env, args.timeout, args.memory_mib, args.bootstrap_lock)
    finally:
        (out / 'report.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
