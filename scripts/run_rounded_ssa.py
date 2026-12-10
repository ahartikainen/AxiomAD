#!/usr/bin/env python3
"""Review fresh extended matrix and rounded SSA extraction and proof targets.

The matrix wrapper has an exact native policy contract; the rounded graph
has only independent real interval calculus, not native interval refinement.
Neither stage changes the L4 maturity registry.
"""
import shutil

from native_integrity import read
from run_exact_matvec_composition import RUST, VERIFY, split_blocks, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_exact_matvec_ssa_classical import contracts as matrix_contracts
from run_exact_ssa_extended import MODULES, SNAPSHOTS
from run_exact_ssa_extended_classical import LOCK as SCALAR_LOCK, contracts as scalar_contracts
from run_wire_refinement import ROOT, digest

MATRIX = ('matvec_ssa_extended', 'exact-matvec-ssa-extended', 'ExactMatvecSsaExtended',
          'exact_matvec_ssa_extended', {
    'NativeExactMatvecSsaExtendedIOProof': (
        'word_roundtrip', 'nat_row_functional', 'nat_row_spec', 'leaves_functional',
        'leaves_spec', 'seed_spec', 'export_spec'),
    'NativeExactMatvecSsaExtendedWrapperProof': (
        'export_functional', 'seed_functional', 'wrapper_functional', 'wrapper_policy',
        'wrapper_policy_value', 'wrapper_complete'),
    'NativeExactMatvecSsaExtendedCalculus': ('downstream_chain', 'partial_x_eq', 'partial_a_eq'),
}, ('NativeExactMatvecSsaExtendedWrapperProof.wrapper_complete',))
INTERVAL = ('rounded_ssa_intervals', 'rounded-ssa', 'RoundedSsa', 'rounded_ssa', {
    'RoundedSsaIntervals': (
        'nearest_lower', 'nearest_upper', 'nearest_magnitude_neighbors', 'widen_contains',
        'add_contains', 'sub_contains', 'neg_contains', 'scale_contains', 'mul_contains',
        'reciprocal_contains', 'div_contains', 'sqrt_contains', 'fma_contains',
        'pair_add_contains', 'pair_mul_contains', 'reverse_edge_contains', 'absolute_error'),
}, ())
MATRIX_LOCK = VERIFY / MATRIX[1] / 'contracts.lock.json'
INTERVAL_LOCK = VERIFY / INTERVAL[1] / 'contracts.lock.json'
MATRIX_BASE = VERIFY / 'exact-matvec-ssa-classical/contracts.lock.json'
WIDE_LOCK = VERIFY / 'wide-rounded-arithmetic/contracts.lock.json'


def merge_sources(observed, lock):
    sources = observed['source_sha256']
    for name, expected in read(lock)['source_sha256'].items():
        if digest((ROOT / name).read_bytes()) != expected:
            raise ValueError('changed dependency source: ' + name)
        if name in sources and sources[name] != expected:
            raise ValueError('conflicting dependency source: ' + name)
        sources[name] = expected
    sources[str(lock.relative_to(ROOT))] = digest(lock.read_bytes())
    return observed


def matrix_lock(modules):
    return merge_sources(stage_contracts(modules, MATRIX, SCALAR_LOCK), MATRIX_BASE)


def interval_lock(modules):
    # The wide arithmetic proof is audited separately by the rounded runner.
    # This source binding makes no claim that RoundedSsa implements the lemmas.
    return merge_sources(stage_contracts(modules, INTERVAL, MATRIX_LOCK), WIDE_LOCK)


def snapshots(original, combined, rounded):
    header, earlier = split_blocks(original)
    for directory, name in (*SNAPSHOTS, ('exact-ssa-extended', 'ExactSsaExtended')):
        _, blocks = split_blocks((VERIFY / directory / (name + '.lean')).read_text())
        if earlier.keys() & blocks.keys():
            raise ValueError('overlapping extraction: ' + name)
        earlier.update(blocks)
    current_header, current = split_blocks(combined)
    if header != current_header or any(current.get(k) != v for k, v in earlier.items()):
        raise ValueError('prior extraction changed')
    extra = {k: v for k, v in current.items() if k not in earlier}
    specs = [('exact_matvec_ssa_extended', MATRIX[1], MATRIX[2], 'public import ExactSsaExtended')]
    if rounded:
        specs += [('wide_rounded_arithmetic', 'wide-rounded-arithmetic', 'WideRoundedArithmetic', None),
                  ('rounded_ssa', INTERVAL[1], INTERVAL[2],
                   'public import ExactMatvecSsaExtended\npublic import WideRoundedArithmetic')]
    result = {}
    count = len(earlier)
    for rust, directory, name, imports in specs:
        path = VERIFY / directory / (name + '.lean')
        reviewed = path.read_text(encoding='utf-8')
        selected = {k: v for k, v in extra.items() if '::' + rust + '::' in k}
        if not selected:
            raise ValueError('missing extraction: ' + name)
        if imports is not None:
            generated = header.replace('public import Aeneas', imports) + '\n' + '\n\n'.join(selected.values()) + '\n\nend native_guards\n'
            if generated != reviewed:
                raise ValueError('changed snapshot: ' + name)
        else:
            _, reviewed_blocks = split_blocks(reviewed)
            if selected != reviewed_blocks:
                raise ValueError('changed wide snapshot')
        result[name] = (reviewed, count, len(selected))
        count += len(selected)
        for k in selected:
            del extra[k]
    if extra:
        raise ValueError('unexpected new extraction declarations')
    return result


def check_extraction(out, extract, original, rounded):
    extension = out / 'extended-matrix-rounded-ssa-extraction'
    extension.mkdir()
    native = (*MODULES, MATRIX[3]) + (('wide_rounded_arithmetic', INTERVAL[3]) if rounded else ())
    lib = (RUST / 'lib.rs').read_text()
    for name in native:
        if lib.count(f'pub mod {name};') != 1:
            raise ValueError('missing public module: ' + name)
        shutil.copyfile(RUST / (name + '.rs'), extension / (name + '.rs'))
    (extension / 'native_guards.rs').write_text(
        (RUST / 'native_guards.rs').read_text() + '\nextern crate self as native_guards;\n' +
        ''.join(f'pub mod {name};\n' for name in native))
    generated = extract('native_guards', 'NativeGuards', extension, 'extended-matrix-rounded-ssa')
    return snapshots(original, generated.read_text(), rounded)


def audit_new(build, audit_module, report, reviewed, rounded, bootstrap_matrix=False, bootstrap_interval=False):
    for name, lock, contracts in (('ssa_extended_classical', SCALAR_LOCK, scalar_contracts),
                                  ('matvec_ssa_classical', MATRIX_BASE, matrix_contracts)):
        if report.get(name, {}).get('status') != 'passed' or contracts(report['modules']) != read(lock):
            raise ValueError('unverified prerequisite: ' + name)
    source, old, new = reviewed[MATRIX[2]]
    (build / (MATRIX[2] + '.lean')).write_text(source)
    audit_module(MATRIX[2], [])
    audit_targets(build, audit_module, VERIFY / MATRIX[1], MATRIX[4], ['AxiomADResearch.' + n for n in MATRIX[5]])
    observed = matrix_lock(report['modules'])
    check_lock(MATRIX_LOCK, observed, bootstrap_matrix)
    report[MATRIX[0]] = {'status': 'passed', 'scope': 'native policy and conditional real chain rule only',
                         'old_blocks_unchanged': old, 'new_blocks': new,
                         'target_theorems': sum(map(len, MATRIX[4].values())),
                         'contract_fingerprints': observed, 'whole_group_l4_promotions': 0}
    if rounded:
        for name in ('WideRoundedArithmetic', INTERVAL[2]):
            source, old, new = reviewed[name]
            (build / (name + '.lean')).write_text(source)
            audit_module(name, [])
        audit_targets(build, audit_module, VERIFY / INTERVAL[1], INTERVAL[4], [])
        observed = interval_lock(report['modules'])
        check_lock(INTERVAL_LOCK, observed, bootstrap_interval)
        report[INTERVAL[0]] = {'status': 'passed', 'scope': 'independent real intervals, no native bound claim',
                              'old_blocks_unchanged': old, 'new_blocks': new,
                              'target_theorems': sum(map(len, INTERVAL[4].values())),
                              'contract_fingerprints': observed, 'whole_group_l4_promotions': 0}
