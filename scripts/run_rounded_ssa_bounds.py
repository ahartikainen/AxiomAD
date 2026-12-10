#!/usr/bin/env python3
"""Fresh endpoint audit followed by exact numerical interval constructor proofs."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from run_exact_matvec_composition import VERIFY, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_rounded_ssa_endpoints import SOURCE as ENDPOINT_SOURCE
from run_wire_refinement import ROOT, CODEGEN_UNSAFE_ALLOWED, audit_log, digest

SOURCE = VERIFY / 'rounded-ssa-bounds'
DEPENDENCY = ENDPOINT_SOURCE / 'contracts.lock.json'
LOCK = SOURCE / 'contracts.lock.json'
DECODER = ROOT / 'research/mathlib/cases/Binary64Certificate.lean'
STAGE = ('rounded_ssa_bounds', SOURCE.name, None, 'rounded_ssa', {
    'NativeRoundedBoundsProof': (
        'point_complete', 'min_finite', 'max_finite', 'bounds_complete',
        'bounds_contains', 'key_zero_upper', 'key_zero_lower',
        'contains_zero_complete', 'positive_complete', 'negate_word_spec',
        'flip_rank', 'flip_rank_neg', 'neg_complete'),
    'RoundedEndpointValues': (
        'units_succ', 'units_strictMono', 'units_zero', 'scaledRank_strictMono',
        'valueAtRank_strictMono', 'value_le_iff', 'value_lt_iff', 'valueAtRank_zero',
        'valueAtRank_nat', 'valueAtRank_neg_nat', 'rank_magnitude',
        'decoder_magnitude', 'decode_value', 'decode_finite_iff', 'finite_rank_bound'),
    'NativeRoundedNumericalBounds': (
        'realAtRank_strictMono', 'realAtRank_zero', 'realAtRank_neg', 'nominal_enclosed',
        'nearest_lower', 'nearest_upper', 'bounds_numerical', 'point_numerical',
        'contains_zero_numerical', 'positive_numerical', 'neg_numerical',
        'realAtRank_nat', 'nearest_signed_positive', 'nearest_signed', 'nearest_word_neighbors'),
}, tuple('NativeRoundedBoundsProof.' + n for n in (
    'point_complete', 'bounds_complete', 'bounds_contains', 'contains_zero_complete',
    'positive_complete', 'neg_complete')) + tuple('NativeRoundedNumericalBounds.' + n for n in (
    'bounds_numerical', 'point_numerical', 'contains_zero_numerical', 'positive_numerical', 'neg_numerical')))


def contracts(modules):
    observed = stage_contracts(modules, STAGE, DEPENDENCY)
    for path in (Path(__file__).resolve(), DECODER):
        observed['source_sha256'][str(path.relative_to(ROOT))] = digest(path.read_bytes())
    return observed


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
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    endpoint = out / 'endpoints'
    build = endpoint / 'build'
    mathlib = args.mathlib.resolve()
    alib = (args.aeneas_lean_lib or args.aeneas / 'backends/lean/.lake/build/lib/lean').resolve()
    report = {'status': 'incomplete', 'scope': 'finite decoded interval construction and exact negation; conditional nearest padding',
              'whole_group_l4_promotions': 0, 'scoped_l4_promotions': 0, 'modules': {}}
    try:
        command = [sys.executable, str(ROOT / 'scripts/run_rounded_ssa_endpoints.py'),
                   '--output', str(endpoint), '--aeneas', str(args.aeneas.resolve()),
                   '--mathlib', str(mathlib), '--nightly', str(args.nightly.resolve()),
                   '--aeneas-lean-lib', str(alib), '--timeout', str(args.timeout),
                   '--memory-mib', str(args.memory_mib)]
        # Reproduce, never bootstrap, the established endpoint lock.
        subprocess.run(command, cwd=ROOT, check=True)
        prior = json.loads((endpoint / 'report.json').read_text(encoding='utf-8'))
        if prior['status'] != 'passed' or prior['contract_fingerprints'] != json.loads(DEPENDENCY.read_text()):
            raise ValueError('endpoint dependency audit did not reproduce its lock')
        report['versions'] = prior['versions']
        report['extraction'] = prior['extraction']
        report['endpoint_contracts_reproduced'] = prior['target_theorems']
        report['modules'].update(prior['modules'])
        manifest = json.loads((mathlib / 'lake-manifest.json').read_text(encoding='utf-8'))
        libraries = [build, alib, mathlib / '.lake/build/lib/lean']
        for package in manifest['packages']:
            lib = mathlib / manifest['packagesDir'] / package['name'] / '.lake/build/lib/lean'
            if lib.is_dir():
                libraries.append(lib)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)))

        def audit_module(name, targets):
            print('Auditing ' + name, flush=True)
            path = build / (name + '.lean')
            source = 'import ResearchAudit\nimport NativeIntegrity\n' + path.read_text(encoding='utf-8')
            source += '\n#auditResearch [' + ', '.join(targets) + ']\n'
            source += ''.join('#print axioms ' + n + '\n' for n in targets)
            source += '#auditNativeContracts\n'
            path.write_text(source, encoding='utf-8')
            log = out / (name + '.log')
            with log.open('w', encoding='utf-8') as fp:
                r = subprocess.run(['lean', '-j1', f'-M{args.memory_mib}', '-DwarningAsError=true',
                                    f'--root={build}', '-o', name + '.olean', name + '.lean'],
                                   cwd=build, env=env, stdout=fp, stderr=subprocess.STDOUT,
                                   timeout=args.timeout)
            if r.returncode:
                raise ValueError('Lean audit failed: ' + str(log))
            text = log.read_text(encoding='utf-8')
            report['modules'][name] = audit_log(text, targets, name)
            return text

        # The existing decoder also defines an unrelated five-constructor Op
        # enum for local arithmetic certificates. Its compiler-generated
        # constructor-index implementation is not part of the finite decoder.
        # Review this one existing helper explicitly; audit_log checks its safe
        # inductive parent and stage_contracts checks the new proof closures.
        # Never permit any other unsafe declaration or reachability from a target.
        CODEGEN_UNSAFE_ALLOWED['Binary64Certificate'] = {
            'AxiomADResearch.Binary64Certificate.Op.ctorIdx._impl'}
        shutil.copyfile(DECODER, build / 'Binary64Certificate.lean')
        audit_module('Binary64Certificate', [])
        audit_targets(build, audit_module, SOURCE, STAGE[4], ['AxiomADResearch.' + n for n in STAGE[5]])
        observed = contracts(report['modules'])
        check_lock(LOCK, observed, args.bootstrap_lock)
        report['contract_fingerprints'] = observed
        report['target_theorems'] = sum(map(len, STAGE[4].values()))
        report['status'] = 'passed'
        print('PASS: native numerical bounds and exact interval negation', flush=True)
    finally:
        (out / 'report.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
