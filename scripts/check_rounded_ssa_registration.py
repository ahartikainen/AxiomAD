#!/usr/bin/env python3
"""Check the registered bounded rounded SSA path and its audit evidence.

Historical evidence is a review receipt, not a substitute for fresh proofs.
The standard CI calls this after its fresh proof, mutation and build stages.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import zipfile

import run_rounded_ssa_policy as policy

ROOT = policy.ROOT
REGISTRY = Path('research/verification/maturity.json')
RECEIPT = policy.SOURCE / 'registration-evidence.json'
PATH_ID = 'bounded_rounded_ssa_exact_policy_words'
PREVIOUS = 'bounded_rounded_ssa_success_words'
RUST_SOURCE = 'research/runtime/rust/src/rounded_ssa.rs'
REPORTS = (
    'wire/report.json', 'exact-negation/report.json', 'exact-arithmetic/report.json',
    'rounded-arithmetic/report.json', 'rounded-ssa-bounds/report.json',
    'rounded-ssa-classical/report.json', 'rounded-ssa-policy/report.json',
)
ORACLES = (
    'exact-arithmetic/rational-oracle.json',
    'rounded-arithmetic/wide-integer-oracle.json',
    'rounded-arithmetic/rounded-ssa-oracle.json',
)
require, sha, read = policy.require, policy.sha, policy.read


def expected_entry(scope, receipt_hash):
    return {
        'level': 4, 'complete': True, 'success_conditional': False,
        'numerical_success_conditional': True, 'total_machine_word_policy': True,
        'complete_policy_admission': True, 'total_finite_admission': False,
        'fail_closed_nonfinite': True,
        'scope': scope['scope'] + ' Nonempty tape of at most 1,048,576 positions, all-active initial leaves and chronological typed instructions; final tape position is the objective.',
        'certified_outputs': ['value trace', 'JVP trace', 'input gradient', 'input HVP'],
        'absolute_error': 'Exact real componentwise max(estimate-lower, upper-estimate) on accepted finite interval endpoints; not an executable rounded radius or a fixed/relative tolerance.',
        'audit': scope['audit'], 'theorems': scope['theorems'],
        'additional_error_theorems': scope['additional_error_theorems'],
        'rust_source': RUST_SOURCE, 'proof_lock': scope['proof_lock'],
        'dependency_proof_lock': scope['dependency_proof_lock'],
        'scope_manifest': str(policy.SCOPE), 'registration_evidence': str(RECEIPT),
        'registration_evidence_sha256': receipt_hash,
        'registration_check': 'scripts/check_rounded_ssa_registration.py',
        'trusted_boundary': 'Pinned Lean/Mathlib/Aeneas/Charon model and Rust compiler/machine integer semantics. Native source refinement, not machine-code or allocator verification.',
        'excluded': '; '.join(scope['excluded']) + '. The direct typed Rust API only; no V3/V4 lowering or mixed precision. Whole-group native_l4.complete remains false.',
    }


def check_registry(root=ROOT):
    lock, scope = policy.check_inputs(root)
    receipt_path = root / RECEIPT
    receipt = read(receipt_path)
    require(receipt['schema_version'] == 1 and receipt['scope'] == PATH_ID, 'wrong registration receipt')
    require(receipt['policy_lock_sha256'] == sha((root / policy.LOCK).read_bytes())
            and receipt['scope_sha256'] == sha((root / policy.SCOPE).read_bytes())
            and receipt['classical_lock_sha256'] == lock['dependency']['sha256'], 'registration proof lock mismatch')
    require(receipt['counts']['policy_theorems'] == len(lock['contracts']) == 90
            and receipt['counts']['policy_declarations'] == lock['declaration_records'] == 396
            and receipt['counts']['classical_theorems'] == 38, 'registration inventory mismatch')
    entries = [e for e in read(root / REGISTRY)['operations'] if e['operation'] == scope['operation']]
    require(len(entries) == 1, 'missing or duplicated typed SSA group')
    native = entries[0]['native_l4']
    require(native['complete'] is False, 'whole typed SSA group must remain incomplete')
    paths = native['verified_scoped_paths']
    require(paths[PREVIOUS]['complete_policy_admission'] is False, 'earlier scoped evidence changed')
    require(paths.get(PATH_ID) == expected_entry(scope, sha(receipt_path.read_bytes())), 'registered policy scope differs from locked specification')
    require(len(receipt['mutation_expectations']) == 43 and receipt['mutation_expectations']['style-only'] is None
            and all(isinstance(v, str) and v for k, v in receipt['mutation_expectations'].items() if k != 'style-only'), 'invalid reviewed mutation inventory')
    return lock, scope, receipt


def check_evidence(get, lock, scope, receipt, commit):
    """Recheck reports, same-commit binding, kernel logs and artifact hashes.

    get reads one relative report path from a fresh directory or an archive.
    Caller supplies the expected commit; no acceptance of mixed-run evidence.
    """
    def obj(name):
        return json.loads(get(name))

    for name in REPORTS:
        require(obj(name).get('status') == 'passed', 'unsuccessful report: ' + name)
    p = obj('rounded-ssa-policy/report.json')
    c = obj('rounded-ssa-classical/report.json')
    require(p['commit'] == commit and p['scope'] == PATH_ID, 'policy commit or scope mismatch')
    require(p['lock_sha256'] == receipt['policy_lock_sha256'] and p['scope_sha256'] == receipt['scope_sha256'], 'policy lock or scope changed')
    require(p['whole_group_l4_promotions'] == 0 and p['whole_library_l4'] is False and p['public_theorem_extra_premises'] == 0, 'unexpected policy scope or premises')
    require(p['target_theorems'] == len(lock['contracts']) and p['declaration_records'] == lock['declaration_records'], 'incomplete permanent audit')
    require(set(p['modules']) == set(lock['modules']), 'permanent module inventory mismatch')
    for key, spec in lock['modules'].items():
        result = p['modules'][key]
        for field in ('module', 'source_sha256', 'theorem_type_sha256', 'declaration_sha256'):
            require(result[field] == spec[field], 'permanent module mismatch: ' + key + '/' + field)
        log = get('rounded-ssa-policy/' + spec['module'] + '.log')
        require(result['status'] == 'passed' and result['log_sha256'] == sha(log), 'permanent log mismatch: ' + key)
        policy.audit_log(log.decode(), spec, scope['public_contracts'])
    dep = p['dependency']
    require(dep['round'] == 150 and dep['target_theorems'] == c['target_theorems'] == 38
            and dep['lock_sha256'] == lock['dependency']['sha256']
            and dep['report_sha256'] == sha(get('rounded-ssa-classical/report.json')), 'classical dependency mismatch')
    require(sha((json.dumps(c['contract_fingerprints'], sort_keys=True, indent=2, ensure_ascii=False) + '\n').encode()) == lock['dependency']['sha256'], 'classical contracts differ')
    for field in ('versions', 'extraction'):
        require(p[field] == c[field] == lock['dependency'][field], 'classical extraction or toolchain mismatch: ' + field)
    full_name = 'full/results.json'
    full = obj(full_name)
    require(full['axiomad_revision'] == commit and full['working_tree_status'] == ''
            and full['contract_integrity'] == 'passed' and full['v4_only'] is False, 'full native audit not clean and complete')
    require(full['cases'] and all(x['status'] == 'passed' and x['returncode'] == 0 and not x['missing_audits'] and not x['unexpected_axioms'] for x in full['cases']), 'full native case failure')
    require(full['native_contracts_checked'] >= receipt['counts']['native_contracts']
            and full['native_helpers_checked'] >= receipt['counts']['native_helpers'], 'native lock inventory regressed')
    fixtures = obj('full/certified-fixtures/summary.json')
    require(fixtures == full['certified_workspace_execution'] and fixtures['fixtures'] == fixtures['accepted'] + fixtures['rejected']
            and fixtures['fixtures'] >= receipt['counts']['runtime_fixtures'] and fixtures['independent_exact_bounds'] >= receipt['counts']['independent_bounds'], 'certified runtime fixtures incomplete')
    require(len(obj('full/certified-fixtures/results.json')) == fixtures['fixtures'], 'missing runtime fixture results')
    for name in ORACLES:
        require(obj(name)['status'] == 'passed', 'oracle failure: ' + name)
    mutations = obj('mutations/mutation-results.json')
    by_name = {m['mutation']: m for m in mutations}
    require(len(by_name) == len(mutations) and set(receipt['mutation_expectations']) <= set(by_name), 'missing or duplicate mutation challenges')
    for name, result in by_name.items():
        positive = name == 'style-only'
        require(result['challenge_passed'] is True and result['expected_acceptance'] is positive
                and (result['returncode'] == 0) is positive, 'mutation challenge failed: ' + name)
        if name in receipt['mutation_expectations']:
            require(result['expected_theorem'] == receipt['mutation_expectations'][name], 'mutation expectation drift: ' + name)
    style = obj('mutations/style-only/results.json')
    require(style['contract_integrity'] == 'passed' and style['v4_only'] is False
            and style['contract_lock_sha256'] == full['contract_lock_sha256']
            and style['registry_sha256'] == full['registry_sha256'], 'positive mutation control incomplete')
    build = obj('build/release-provenance.json')
    require(build['commit'] == commit and build['audit_report_sha256'] == sha(get(full_name))
            and build['contract_lock_sha256'] == full['contract_lock_sha256']
            and build['rust_scope'] == full['rust_scope'], 'release provenance mismatch')
    require(build['artifacts'] and any(n.endswith(('.so', '.dll', '.dylib')) for n in build['artifacts']), 'no native release artifact')
    for name, record in build['artifacts'].items():
        require(Path(name).name == name, 'invalid release artifact name')
        data = get('build/' + name)
        require(len(data) == record['bytes'] and sha(data) == record['sha256'], 'release artifact mismatch: ' + name)
    return {'status': 'passed', 'scope': PATH_ID, 'commit': commit,
            'policy_theorems': len(lock['contracts']), 'policy_declarations': lock['declaration_records'],
            'classical_theorems': c['target_theorems'], 'mutation_challenges': len(mutations),
            'native_audit_cases': len(full['cases']), 'runtime_fixtures': fixtures['fixtures'],
            'release_artifacts': len(build['artifacts']), 'whole_group_l4': False, 'whole_library_l4': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--check-only', action='store_true')
    group.add_argument('--report-dir', type=Path)
    group.add_argument('--historical-archive', type=Path)
    args = parser.parse_args()
    lock, scope, receipt = check_registry()
    if args.check_only:
        print('PASS: registered bounded rounded SSA L4 scope and historical receipt')
        return
    if args.historical_archive:
        require(sha(args.historical_archive.read_bytes()) == receipt['archive_sha256'], 'historical archive hash mismatch')
        with zipfile.ZipFile(args.historical_archive) as z:
            for name, digest in receipt['evidence_sha256'].items():
                require(sha(z.read(name)) == digest, 'historical evidence hash mismatch: ' + name)
            result = check_evidence(z.read, lock, scope, receipt, receipt['audited_commit'])
        print(json.dumps(dict(result, evidence_kind='historical_review'), sort_keys=True))
        return
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    directory = args.report_dir.resolve()
    result = check_evidence(lambda name: (directory / name).read_bytes(), lock, scope, receipt, commit)
    policy.write(directory / 'rounded-ssa-registration.json', dict(result, evidence_kind='fresh_ci'))
    print('PASS: fresh scoped rounded SSA L4 registration evidence')


if __name__ == '__main__':
    main()
