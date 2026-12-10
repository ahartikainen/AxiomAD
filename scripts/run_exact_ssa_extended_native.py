#!/usr/bin/env python3
"""Audit the extended native SSA admission policy, separately from calculus."""
from native_integrity import read
from run_exact_matvec_composition import VERIFY, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_exact_ssa_extended import contracts as edge_contracts, SOURCES as EDGES
from run_exact_extended_arithmetic import extended_contracts, LOCK as EXTENDED

SOURCES = VERIFY / 'exact-ssa-extended-native'
LOCK = SOURCES / 'contracts.lock.json'
STAGE = ('ssa_extended_native', SOURCES.name, None, 'exact_ssa_extended', {
    'NativeExactSsaExtendedLocal': (
        'neg_functional', 'neg_policy_spec', 'checked_unary_functional',
        'checked_binary_functional', 'local_functional', 'read_pair',
        'local_spec', 'local_complete',
    ),
    'NativeExactSsaExtendedTraversal': (
        'prefix_functional', 'prefix_failure', 'prefix_invariant',
        'input_functional', 'input_length', 'input_spec', 'forward_functional',
        'forward_lengths', 'forward_spec',
    ),
    'NativeExactSsaExtendedReverse': (
        'optional_length', 'node_length', 'init_loop_spec', 'initial_spec',
        'reverse_functional', 'reverse_length', 'reverse_policy_functional',
        'reverse_loop_spec', 'reverse_spec',
    ),
    'NativeExactSsaExtendedAdmission': (
        'policy_functional', 'run_spec', 'native_functional', 'policy_shape', 'admission_complete',
    ),
}, ('NativeExactSsaExtendedLocal.local_complete', 'NativeExactSsaExtendedAdmission.admission_complete'))


def contracts(modules):
    return stage_contracts(modules, STAGE, EDGES / 'contracts.lock.json')


def audit_native(build, audit_module, report, bootstrap=False):
    if report.get('ssa_extended_edges', {}).get('status') != 'passed':
        raise ValueError('extended native audit requires locked ordered edge dependency')
    if report.get('extended', {}).get('status') != 'passed':
        raise ValueError('extended native audit requires audited sqrt/FMA jets')
    if edge_contracts(report['modules']) != read(EDGES / 'contracts.lock.json'):
        raise ValueError('extended edge dependency lock mismatch')
    if extended_contracts(report['modules']) != read(EXTENDED):
        raise ValueError('extended arithmetic dependency lock mismatch')
    targets, public = STAGE[4:]
    audit_targets(build, audit_module, SOURCES, targets,
                  ['AxiomADResearch.' + n for n in public])
    observed = contracts(report['modules'])
    check_lock(LOCK, observed, bootstrap)
    report[STAGE[0]] = {'status': 'passed',
                        'target_theorems': sum(map(len, targets.values())),
                        'contract_fingerprints': observed,
                        'whole_group_l4_promotions': 0}
    print('PASS: extended native SSA admission policy (not classical AD)', flush=True)
