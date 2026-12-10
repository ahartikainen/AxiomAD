#!/usr/bin/env python3
"""Audit independent extended-SSA calculus, not native classical AD."""
from native_integrity import ROOT, read
from run_wire_refinement import digest
from run_exact_matvec_composition import VERIFY, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_exact_ssa_extended_native import LOCK as NATIVE_LOCK, contracts as native_contracts
from run_exact_ssa_post import STAGES as POST_STAGES

SOURCES = VERIFY / 'exact-ssa-extended-calculus'
LOCK = SOURCES / 'contracts.lock.json'
TRANSPOSE = VERIFY / 'exact-ssa-transpose' / 'contracts.lock.json'
SEEDS = VERIFY / 'exact-ssa-seeds' / 'contracts.lock.json'
STAGE = ('ssa_extended_calculus', SOURCES.name, None, 'exact_ssa_extended', {
    'NativeExactSsaExtendedCalculus': (
        'coefficient_targets', 'local_chain', 'coefficient_differentiable',
        'fold_length', 'fold_pairing', 'step_pairing', 'sweep_length', 'sweep_pairing',
    ),
}, ())


def contracts(modules):
    observed = stage_contracts(modules, STAGE, NATIVE_LOCK)
    sources = observed['source_sha256']
    for name, expected in read(TRANSPOSE)['source_sha256'].items():
        if digest((ROOT / name).read_bytes()) != expected:
            raise ValueError('transpose dependency source changed: ' + name)
        if name in sources and sources[name] != expected:
            raise ValueError('incompatible dependency locks: ' + name)
        sources[name] = expected
    sources[str(TRANSPOSE.relative_to(ROOT))] = digest(TRANSPOSE.read_bytes())
    return observed


def audit_calculus(build, audit_module, report, bootstrap=False):
    if report.get('ssa_extended_native', {}).get('status') != 'passed':
        raise ValueError('extended calculus requires audited native admission')
    if report.get('ssa_transpose', {}).get('status') != 'passed':
        raise ValueError('extended calculus requires audited transpose dependency')
    if native_contracts(report['modules']) != read(NATIVE_LOCK):
        raise ValueError('native admission dependency lock mismatch')
    if stage_contracts(report['modules'], POST_STAGES[2], SEEDS) != read(TRANSPOSE):
        raise ValueError('transpose dependency lock mismatch')
    targets, _ = STAGE[4:]
    audit_targets(build, audit_module, SOURCES, targets, [])
    observed = contracts(report['modules'])
    check_lock(LOCK, observed, bootstrap)
    report[STAGE[0]] = {'status': 'passed',
                        'target_theorems': sum(map(len, targets.values())),
                        'contract_fingerprints': observed,
                        'whole_group_l4_promotions': 0}
    print('PASS: independent extended SSA calculus (not native classical AD)', flush=True)
