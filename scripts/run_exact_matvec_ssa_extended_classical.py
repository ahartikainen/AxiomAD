#!/usr/bin/env python3
"""Audit the complete classical nine-operator matrix-vector SSA wrapper."""
from native_integrity import read
from run_exact_matvec_composition import VERIFY, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_rounded_ssa import MATRIX_LOCK, matrix_lock

SOURCES = VERIFY / 'exact-matvec-ssa-extended-classical'
LOCK = SOURCES / 'contracts.lock.json'
MODULE = 'NativeExactMatvecSsaExtendedClassicalProof'
STAGE = ('matvec_ssa_extended_classical', SOURCES.name, None,
         'exact_matvec_ssa_extended', {MODULE: (
             'input_curve_deriv', 'row_matches', 'word_matches_value', 'seed_get',
             'input_along_matches', 'ad_along_matches', 'matches_eventually',
             'column_matches', 'matrix_matches', 'exported_get',
             'wrapper_classical_value', 'classical_complete',
         )}, (MODULE + '.classical_complete',))


def contracts(modules):
    return stage_contracts(modules, STAGE, MATRIX_LOCK)


def audit_classical(build, audit_module, report, bootstrap=False):
    if report.get('matvec_ssa_extended', {}).get('status') != 'passed':
        raise ValueError('extended matrix classical audit requires the verified wrapper')
    if matrix_lock(report['modules']) != read(MATRIX_LOCK):
        raise ValueError('extended matrix dependency lock mismatch')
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
    print('PASS: exact nine-operator classical matrix SSA AD (scoped L4)', flush=True)
