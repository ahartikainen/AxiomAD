#!/usr/bin/env python3
"""Round 150: classical rounded SSA derivatives and exact real error radii.

The official entry point reproduces the complete native graph proof chain
from fresh extraction before compiling the new calculus modules separately.
No established contract lock can be overwritten by this runner.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

from run_exact_matvec_composition import VERIFY, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_rounded_ssa_graph import LOCK as GRAPH_LOCK
from run_wire_refinement import ROOT, audit_log, digest

SOURCE = VERIFY / 'rounded-ssa-classical'
LOCK = SOURCE / 'contracts.lock.json'
TARGETS = {
    'NativeRoundedClassicalLocal': (
        'coefficient_targets', 'local_chain', 'domain_eq', 'local_congr',
        'value_jet', 'coefficient_jets',
    ),
    'NativeRoundedClassicalForward': (
        'curve_prefix', 'curve_input', 'curve_instruction', 'curve_differentiable',
        'curve_coeff_differentiable', 'forward_jets', 'input_jet',
        'accepted_forward_jets', 'domain_near', 'graph_domain_near',
    ),
    'NativeRoundedClassicalReverse': (
        'initial_jets', 'accumulate_jets', 'node_jets', 'reverse_jets',
        'accumulate_pairing', 'node_pairing', 'step_pairing', 'initial_pairing',
        'sweep_pairing', 'basis_pairing',
    ),
    'NativeRoundedClassical': (
        'value_agree', 'domain_agree', 'tangent_agree', 'trace_agree',
        'trace_ok_agree', 'trace_tangent', 'classical_partial', 'accepted_reverse_jets',
        'word_error', 'pair_error', 'public_forward_classical', 'public_ad_classical',
    ),
}
PUBLIC = ('NativeRoundedClassical.public_forward_classical',
          'NativeRoundedClassical.public_ad_classical')
STAGE = ('rounded_ssa_classical', SOURCE.name, None, 'rounded_ssa', TARGETS, PUBLIC)


def contracts(modules):
    observed = stage_contracts(modules, STAGE, GRAPH_LOCK)
    path = Path(__file__).resolve()
    observed['source_sha256'][str(path.relative_to(ROOT))] = digest(path.read_bytes())
    return observed


def audit_classical(build, graph, dependency, arithmetic, report, env, timeout, memory_mib, bootstrap=False):
    previous = json.loads((graph / 'report.json').read_text(encoding='utf-8'))
    if previous.get('status') != 'passed' or previous.get('contract_fingerprints') != json.loads(GRAPH_LOCK.read_text()):
        raise ValueError('round 149 graph contract not reproduced')
    report['dependency'] = {'round': 149, 'status': 'passed',
                            'lock_sha256': digest(GRAPH_LOCK.read_bytes()),
                            'target_theorems': previous['target_theorems']}
    report['versions'] = previous['versions']
    report['extraction'] = previous['extraction']
    # The official CLI freshly generates this dependency chain. The helper
    # also supports a focused local audit against previously audited modules.
    div_dir = arithmetic / 'round146'
    hull_dir = div_dir / 'round145'
    base_dir = hull_dir / 'round144'
    modules = {}
    for directory in (base_dir, hull_dir, div_dir, arithmetic, dependency, graph):
        dep = json.loads((directory / 'report.json').read_text(encoding='utf-8'))
        if dep.get('status') != 'passed':
            raise ValueError('dependency audit failed: ' + str(directory))
        modules.update(dep['modules'])
    out = Path(report['output'])

    def audit_module(name, targets):
        path = build / (name + '.lean')
        source = 'import ResearchAudit\nimport NativeIntegrity\n' + path.read_text(encoding='utf-8')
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

    audit_targets(build, audit_module, SOURCE, TARGETS, ['AxiomADResearch.' + n for n in PUBLIC])
    observed = contracts(modules)
    check_lock(LOCK, observed, bootstrap)
    report['contract_fingerprints'] = observed
    report['target_theorems'] = sum(map(len, TARGETS.values()))
    report['public_theorem_extra_premises'] = 0
    report['status'] = 'passed'
    print('PASS: classical rounded SSA value, JVP, gradient, HVP and error radii', flush=True)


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
    graph = out / 'round149'
    dependency = graph / 'round148'
    arithmetic = dependency / 'round147'
    build = out / 'build'
    build.mkdir()
    report = {'status': 'incomplete', 'scope': 'successful native rounded scalar SSA classical derivatives and error radii',
              'whole_group_l4_promotions': 0, 'modules': {}, 'output': str(out)}
    try:
        command = [sys.executable, str(ROOT / 'scripts/run_rounded_ssa_graph.py'),
                   '--mathlib', str(mathlib), '--aeneas', str(aeneas), '--nightly', str(nightly),
                   '--aeneas-lean-lib', str(alib), '--output', str(graph),
                   '--memory-mib', str(args.memory_mib), '--timeout', str(args.timeout)]
        print('Reproduce round 149 and all reviewed native declarations', flush=True)
        with (out / 'round149.log').open('w', encoding='utf-8') as fp:
            subprocess.run(command, cwd=ROOT, stdout=fp, stderr=subprocess.STDOUT, check=True)
        manifest = json.loads((mathlib / 'lake-manifest.json').read_text(encoding='utf-8'))
        libs = [build, graph / 'build', dependency / 'build', arithmetic / 'build', arithmetic / 'round146/build',
                arithmetic / 'round146/round145/build', arithmetic / 'round146/round145/round144/build',
                alib, mathlib / '.lake/build/lib/lean']
        for package in manifest['packages']:
            lib = mathlib / manifest['packagesDir'] / package['name'] / '.lake/build/lib/lean'
            if lib.is_dir():
                libs.append(lib)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), CARGO_NET_OFFLINE='true')
        audit_classical(build, graph, dependency, arithmetic, report, env, args.timeout, args.memory_mib, args.bootstrap_lock)
    finally:
        (out / 'report.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
