#!/usr/bin/env python3
"""Audit the complete exact nine-operator scalar SSA classical refinement."""
from native_integrity import read
from run_exact_matvec_composition import VERIFY, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_exact_ssa_extended_calculus import LOCK as CALCULUS_LOCK, contracts as calculus_contracts
from run_exact_ssa_extended_native import LOCK as NATIVE_LOCK, contracts as native_contracts

SOURCES = VERIFY / 'exact-ssa-extended-classical'
LOCK = SOURCES / 'contracts.lock.json'
STAGE = ('ssa_extended_classical', SOURCES.name, None, 'exact_ssa_extended', {
    'NativeExactSsaExtendedCurves': (
        'transfer', 'matches_at', 'unary_curve', 'binary_curve', 'unary_jet_curve',
        'binary_jet_curve', 'unary_success', 'binary_success', 'fma_success', 'local_matches',
    ),
    'NativeExactSsaExtendedGraphCurves': (
        'matches_append', 'input_prefix_matches', 'forward_prefix_matches',
        'accumulation_matches', 'optional_matches', 'split_edges', 'node_matches',
        'edge_tape_length', 'edge_tape_get', 'reverse_prefix_matches', 'policy_curves',
    ),
    'NativeExactSsaExtendedClassical': (
        'input_curves_length', 'input_curves_get', 'trace_lengths', 'trace_old',
        'trace_stable', 'trace_last', 'edge_old', 'edge_stable', 'edge_coord',
        'domain_near', 'accepted_near', 'value_agree', 'domain_agree', 'tangent_agree',
        'trace_agree', 'trace_ok_agree', 'trace_differentiable', 'trace_tangent',
        'classical_partial', 'accepted_classical', 'classical_complete',
    ),
}, ('NativeExactSsaExtendedClassical.classical_complete',))


def contracts(modules):
    return stage_contracts(modules, STAGE, CALCULUS_LOCK)


def audit_classical(build, audit_module, report, bootstrap=False):
    for name in ('ssa_extended_native', 'ssa_extended_calculus'):
        if report.get(name, {}).get('status') != 'passed':
            raise ValueError('extended classical audit requires ' + name)
    if native_contracts(report['modules']) != read(NATIVE_LOCK):
        raise ValueError('extended native dependency lock mismatch')
    if calculus_contracts(report['modules']) != read(CALCULUS_LOCK):
        raise ValueError('extended calculus dependency lock mismatch')
    targets, public = STAGE[4:]
    audit_targets(build, audit_module, SOURCES, targets,
                  ['AxiomADResearch.' + n for n in public])
    observed = contracts(report['modules'])
    check_lock(LOCK, observed, bootstrap)
    report[STAGE[0]] = {'status': 'passed',
                        'target_theorems': sum(map(len, targets.values())),
                        'contract_fingerprints': observed,
                        'public_theorem_extra_premises': 0,
                        'scoped_l4_promotions': 1,
                        'whole_group_l4_promotions': 0}
    print('PASS: complete exact extended SSA classical AD (scoped L4)', flush=True)
