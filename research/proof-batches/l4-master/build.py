#!/usr/bin/env python3
"""Expand the reviewed L4 inventory into explicit, open closure contracts.

This is a planning/checking tool, not a proof runner or a certification gate.
Every item requires reviewed discharge evidence; the catalog never promotes L4.
"""
from __future__ import annotations

import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
HERE = 'research/proof-batches/l4-master/'


def read(root, name):
    return json.loads((root / name).read_text(encoding='utf-8'))


def load_coverage(root):
    spec = importlib.util.spec_from_file_location(
        'l4_reviewed_coverage', root / 'research/proof-batches/l4-coverage/check.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.build(root)


# Shared contracts are discharged once, then reused by every relevant operation.
SHARED = {
    'scope': ([], 'Enumerate all public Rust, Python, FFI and importer entry points, overloads, supported shapes, precision modes, aliases and reachable callers. Match each to an independent specification; require a reviewed obligation for every newly discovered path.', ['research/runtime/rust/src/lib.rs', 'research/runtime/rust/src/ffi.rs', 'research/runtime/stan_mir.py']),
    'trusted-boundary': ([], 'Explicitly define the L4 trusted computing base: Lean kernel, extraction model, compiler, machine arithmetic, ISA, external libraries, platform and allocation assumptions. Prove or explicitly scope out each unverified boundary; never equate source extraction with machine-code verification.', ['VERIFICATION.md', 'research/verification/maturity.json']),
    'float-formats': (['trusted-boundary'], 'For each supported IEEE format, establish raw encoding/decoding, signed zeros, normals/subnormals, infinities/NaNs or exact rejection, nearest-even cells, overflow/underflow and bit reinterpretation. Verify conversions, including binary16/bfloat16 and mixed precision.', ['research/runtime/rust/src/native_guards.rs', 'research/runtime/rust/src/rounded_arithmetic.rs', 'research/runtime/rust/src/wide_rounded_arithmetic.rs']),
    'provider': (['float-formats'], 'Specify every actual numerical provider, including hardware or library kernels. Prove an exact or rigorous error contract for each value and required derivative, or replace it with a certified implementation or fail-closed verifier. Include rounding, range reduction and exceptional behavior.', ['research/runtime/rust/src/checked_scalar.rs', 'research/runtime/rust/src/v4_special.rs', 'research/runtime/rust/src/v4_arithmetic.rs']),
    'shapes': (['scope'], 'Prove typed shape/extent, index-base, layout, broadcasting, slicing, activity, zero-size and checked size arithmetic contracts. All admitted addresses must be in bounds; all address and dimension calculations must match independent shape semantics.', ['research/runtime/rust/src/structured/mod.rs', 'research/runtime/rust/src/v4_bulk.rs', 'research/runtime/rust/src/native_guards.rs']),
    'lowering': (['scope', 'shapes', 'trusted-boundary'], 'Prove actual public AST/MIR/API to typed V3/V4/prepared plan refinement: opcode selection, overloads, constants, index/activity, shapes, domains, and output register identity. Prove rejection equivalence with an independent declared policy, not the implementation itself.', ['research/runtime/stan_mir.py', 'research/runtime/rust/src/v4.rs', 'research/runtime/rust/src/v4_bulk.rs']),
    'memory': (['scope', 'shapes', 'trusted-boundary'], 'Prove actual arena/free-list search termination and completeness relative to resource limits, checked size arithmetic, nonaliasing of live values, liveness-to-certificate generation, initialization before read, and observable allocation failures.', ['research/runtime/rust/src/v4_bulk.rs', 'research/runtime/rust/src/native_guards.rs']),
    'schedule': (['lowering', 'memory'], 'Prove full chronological forward and reverse order for shaped and scalar execution, local derivative edge multiplicity, output seeding, active/inactive handling, repeated indices and ordered accumulation. Relate actual schedule to independent graph semantics.', ['research/runtime/rust/src/v4.rs', 'research/runtime/rust/src/v4_bulk.rs', 'research/runtime/rust/src/rounded_ssa.rs']),
    'trace': (['provider', 'schedule'], 'Prove the actual producer and consumer of arithmetic traces and certificates, every read/write and result-register mapping, with full-graph value/JVP/VJP/HVP error propagation. Do not accept a detached caller-supplied trace as evidence for unrelated execution.', ['research/runtime/rust/src/native_guards.rs', 'research/runtime/rust/src/v4_bulk.rs', 'research/runtime/native_certificate.py']),
    'optimizer': (['lowering', 'provider'], 'Prove actual fixed-data folding, common-subexpression/structured rewrites, sufficient-statistics, QR/compression and fusion preserve declared value and derivative semantics, numerical error budgets, observable eager failure, and active input/shape mappings.', ['research/runtime/rust/src/v4_bulk/fold.rs', 'research/runtime/rust/src/v4_bulk/optimize.rs', 'research/runtime/qr_experiment.py']),
    'ffi': (['scope', 'trusted-boundary', 'shapes'], 'Prove or explicitly scope FFI buffer ownership, pointer validity, lifetimes, lengths, strides, dtype and error translation. Cover Python/native API round trips and output aliasing; verify unsafe code under explicit caller assumptions.', ['research/runtime/rust/src/ffi.rs', 'research/runtime/native.py']),
    'audit': (['trusted-boundary'], 'Require pinned fresh extraction and kernel audits, no unexpected axioms or unreviewed premises, source and theorem fingerprint closure, mutation rejection, independent numerical/runtime regressions and reproducible certification evidence. No proof promotion from a static report.', ['research/proof-batches/l4-coverage/check.py', 'scripts/native_integrity.py']),
}

# Maturity and implementation inventories overlap but do not have the same scope.
# Map related label obligations explicitly. Group-specific obligations are kept
# even when there is no corresponding operation label (e.g. arena/triangular solve).
MATURITY_LABELS = {
    'neg': ['neg', 'PMinus__'], 'square': ['square'], 'exp': ['exp'], 'log': ['log'],
    'reciprocal': ['inv'], 'softplus': ['softplus', 'log1p_exp'], 'sigmoid': ['sigmoid', 'inv_logit'],
    'linear': ['multiply', 'Times__', 'dot_product', 'diag_pre_multiply', 'quad_form_diag'],
    'sum': ['sum', 'cumulative_sum'], 'gather': ['col', 'segment', 'sub_col', 'tail'],
    'scatter': ['col', 'segment', 'sub_col', 'tail'], 'triangular-solve': [],
    'add': ['add', 'Plus__'], 'mul': ['EltTimes__', 'multiply', 'Times__'], 'sub': ['subtract', 'Minus__'],
    'div': ['divide', 'Divide__', 'EltDivide__'], 'fma': ['fma'], 'sqrt': ['sqrt'],
    'normal_lpdf': ['normal_lpdf', 'normal_id_glm_lpdf', 'std_normal_lpdf'],
    'cauchy_lpdf': ['cauchy_lpdf'], 'lognormal_lpdf': ['lognormal_lpdf'], 'logistic_lpdf': ['logistic_lpdf'],
    'float-cast': ['numeric_cast', 'precision_selection'], 'integer-arithmetic': ['numeric_cast', 'Plus__', 'Minus__', 'Times__'],
    'categorical-index': ['categorical_lpmf', 'categorical_logit_lpmf'],
    'boolean-select': ['Equals__', 'NEquals__', 'Geq__', 'Greater__', 'Leq__', 'Less__', 'PNot__'],
    'typed-ssa': [], 'memory-arena': [],
    'bernoulli_logit_lpmf': ['bernoulli_logit_lpmf', 'bernoulli_logit_glm_lpmf'],
    'poisson_log_lpmf': ['poisson_log_lpmf', 'poisson_log_glm_lpmf'],
    'fixed_data_folding': ['fixed_data_folding'], 'simd_lanes': ['simd_lanes'],
    'gamma_lpdf': ['gamma_lpdf'], 'beta_lpdf': ['beta_lpdf'],
    'gamma-family': ['gamma', 'tgamma', 'lgamma', 'digamma', 'trigamma', 'polygamma'],
    'incomplete-gamma': ['gamma_p', 'gamma_q', 'gamma_cdf', 'gamma_lcdf', 'gamma_lccdf'],
    'incomplete-beta': ['beta_cdf', 'beta_inc', 'inc_beta', 'beta_lcdf', 'beta_lccdf', 'inv_inc_beta'],
    'gaussian-cdf-inverse-erf': ['Phi', 'normal_cdf', 'normal_lcdf', 'normal_lccdf', 'inv_Phi', 'erf', 'erfc', 'inv_erfc'],
    'bessel-j-i-k': ['bessel_first_kind', 'modified_bessel_first_kind', 'modified_bessel_second_kind'],
}

DIMENSIONS = {
    'spec': 'Freeze independent reference function/relation, overloads, rank, active arguments and exceptional/domain policy. Reuse an existing reference theorem only if its hypotheses and scope cover the declared behavior.',
    'lowering': 'Bind each actual native route and opcode/alias to the reference, proving argument order, shapes, activity, output and error mapping. Implement missing paths or prove a composed implementation rather than assume that a building block is a complete operator.',
    'admission': 'Prove soundness and completeness of the declared admission/rejection policy, including all shape/domain/nonfinite/overflow/resource guards and boundary cases. Distinguish invalid inputs from conservative numerical rejection. Do not assert all finite inputs succeed.',
    'derivatives': 'For all applicable active inputs, prove classical value, JVP, VJP/gradient and HVP correspondence through actual ordered local and graph recurrences; repeated operands and shape reductions included. For discrete or nonsmooth cases prove the specified inactive/branch/subgradient/rejection policy instead of claiming nonexistent derivatives.',
    'numerical': 'Prove exact discrete/bitwise correspondence or rigorous error enclosures for value and applicable derivatives, including all supported precisions, accumulation order, cancellation, underflow/overflow and provider approximations. All error constants and acceptance criteria must be independently justified.',
    'certify': 'Close all reviewed overloads and paths, with actual extracted caller/executor theorems, fresh kernel and lock replay, mutation and independent numerical/runtime tests. Record exact exclusions/trusted boundaries and justify any nonapplicability. A candidate proof or a passing test alone cannot close this item.',
}


def build(root=ROOT, report=None):
    root = Path(root).resolve()
    report = load_coverage(root) if report is None else report
    if report['integrity_status'] != 'passed':
        raise ValueError('reviewed coverage integrity failed')
    focus = read(root, HERE + 'operation-focus.json')
    labels = {r['operation']: r for r in report['operation_labels']}
    categories = {r['group']: r for r in report['implementation_groups']}
    maturity = {r['operation']: r for r in report['maturity_groups']}
    if set(focus) != set(labels) or set(MATURITY_LABELS) != set(maturity):
        raise ValueError('operation or maturity inventory changed; review the target definitions')
    if any(not set(v) <= labels.keys() for v in MATURITY_LABELS.values()):
        raise ValueError('maturity map references unreviewed labels')
    native = {a['id']: a for a in read(root, 'research/verification/native-registry.json')['algorithms']}
    tasks = {}

    def add(key, kind, target, goal, deps=(), sources=(), **extra):
        if key in tasks:
            raise ValueError('duplicate task: ' + key)
        if not goal.strip():
            raise ValueError('empty obligation: ' + key)
        sources = sorted(set(sources))
        for p in sources:
            if not (root / p).is_file() or not (root / p).resolve().is_relative_to(root):
                raise ValueError('missing or unsafe source: ' + p)
        tasks[key] = dict(id=key, kind=kind, target=target, status='scope_closure_open',
                          contract=goal, depends_on=sorted(set(deps)), reviewed_sources=sources, **extra)
        return key

    def sh(*names):
        return ['shared:' + n for n in names]

    for name, (deps, goal, sources) in SHARED.items():
        add('shared:' + name, 'shared_contract', name, goal, sh(*deps), sources)

    for op, row in sorted(labels.items()):
        group = categories[row['group']]
        prefix = 'operation:' + op + ':'
        source = group['reviewed_sources']
        common = dict(operation_group=row['group'], semantic_target=focus[op],
                      reference_cases=row['reference_cases'], native_inventory_status=row['native_inventory_status'],
                      remaining=group['remaining'])
        add(prefix + 'spec', 'operation_contract', op, DIMENSIONS['spec'], sh('scope'), source,
            dimension='spec', **common)
        impl = []
        if row['native_inventory_status'] == 'missing_dedicated':
            impl = [add(prefix + 'implementation', 'implementation_gap', op,
                        'Design and implement the missing dedicated or verified composed execution path, including public overloads and error handling. Freeze the actual algorithm and its extraction/verification boundary before attempting native correspondence.',
                        [prefix + 'spec'], source, **common)]
        add(prefix + 'lowering', 'operation_contract', op, DIMENSIONS['lowering'],
            [prefix + 'spec', *impl, *sh('lowering', 'shapes')], source, dimension='lowering', **common)
        add(prefix + 'admission', 'operation_contract', op, DIMENSIONS['admission'],
            [prefix + 'spec', prefix + 'lowering'], source, dimension='admission', **common)
        add(prefix + 'derivatives', 'operation_contract', op, DIMENSIONS['derivatives'],
            [prefix + 'admission', *sh('schedule')], source, dimension='derivatives', **common)
        add(prefix + 'numerical', 'operation_contract', op, DIMENSIONS['numerical'],
            [prefix + 'derivatives', *sh('provider', 'trace')], source, dimension='numerical', **common)
        add(prefix + 'certify', 'operation_contract', op, DIMENSIONS['certify'],
            [prefix + 'numerical', *sh('audit', 'ffi')], source, dimension='certify', **common)

    helper_ids = []
    for row in sorted(report['native_helpers'], key=lambda x: x['id']):
        h = row['id']
        symbol = native[h]['rust_symbol']
        caller_ids = []
        for caller in row['callers']:
            source = caller['source']
            # Lexical anchors are navigation aids, not an exhaustive call graph.
            anchors = [i for i, line in enumerate((root / source).read_text(encoding='utf-8').splitlines(), 1)
                       if re.search(r'\b' + re.escape(symbol) + r'\s*\(', line)]
            caller_ids.append(add('caller:' + h + ':' + source, 'caller_file_contract', h,
                'Enumerate every actual call site in this file, including indirect/wrapped calls. Prove its preconditions, result and error propagation against the locked helper theorem; bind returned values to the caller semantics.',
                sh('scope', 'lowering'), [row['source'], source], caller_source=source,
                rust_symbol=symbol, lexical_call_line_hints=anchors, existing_helper_theorem=row['theorem']))
        helper_ids.append(add('helper:' + h, 'native_helper_closure', h,
            'Close all public and internal caller correspondence, including any calls within the helper module. Replay the locked extracted theorem and prove every reachable use; for absent caller inventory, establish internal-only use or reviewed unreachability rather than assume no callers.',
            [*caller_ids, *sh('scope', 'audit')], [row['source']], rust_symbol=symbol,
            existing_helper_theorem=row['theorem'], registered_external_caller_files=len(caller_ids)))

    conditional_ids = []
    for row in report['conditional_native_obligations']:
        conditional_ids.append(add('conditional:' + row['id'], 'conditional_native_contract', row['id'],
            row['remaining'] + ' Establish the corresponding unconditional scoped native theorem from the actual admitted producer/caller, or retain an explicit unclosed assumption.',
            sh('schedule', 'trace', 'memory'), ['research/runtime/rust/src/native_guards.rs'], lean_module=row['module']))

    category_ids = []
    for name, row in sorted(categories.items()):
        category_ids.append(add('category:' + name, 'implementation_category_gate', name,
            'Close all member operation contracts and the category-specific integration scope: ' + row['required_contracts'][-1],
            ['operation:' + op + ':certify' for op in row['labels']], row['reviewed_sources'],
            required_contracts=row['required_contracts'], remaining=row['remaining'], labels=row['labels']))

    maturity_ids = []
    for name, row in sorted(maturity.items()):
        related = MATURITY_LABELS[name]
        sources = [p for op in related for p in categories[labels[op]['group']]['reviewed_sources']]
        sources += [p['rust_source'] for p in row['verified_scoped_paths']]
        if name in ('typed-ssa', 'memory-arena', 'gather', 'scatter', 'triangular-solve'):
            sources += ['research/runtime/rust/src/v4.rs', 'research/runtime/rust/src/v4_bulk.rs', 'research/runtime/rust/src/structured/mod.rs']
        if name == 'triangular-solve':
            sources += ['research/runtime/rust/src/structured/solve.rs']
        deps = ['operation:' + op + ':certify' for op in related]
        # These are integration gates, not duplicates of a single scalar op.
        deps += sh('schedule', 'trace', 'audit', 'ffi')
        if name in ('typed-ssa', 'memory-arena'):
            deps += conditional_ids + helper_ids
        if name in ('fixed_data_folding', 'linear', 'normal_lpdf'):
            deps += sh('optimizer')
        maturity_ids.append(add('maturity:' + name, 'maturity_group_gate', name,
            'Establish the entire reviewed native group, including its non-alias-specific obligations: ' + row['required_contracts'][-1],
            deps, sources, required_contracts=row['required_contracts'], remaining=row['remaining'],
            related_labels=related, existing_scoped_paths=[p['id'] for p in row['verified_scoped_paths']]))

    add('whole-library:l4', 'whole_library_gate', 'AxiomAD',
        'Independently replay every closed scope, reconcile the complete public surface, implement the reviewed whole-group certification gates and prove all claimed paths are covered. Any unresolved obligation, unsupported advertised path or invalid evidence blocks whole-library L4.',
        [*maturity_ids, *category_ids, *helper_ids, *conditional_ids, *sh(*SHARED)],
        ['research/verification/maturity.json', 'research/verification/implementation-coverage.json', 'research/proof-batches/l4-coverage/check.py'])

    banks = []
    bank_problems = {}
    for filename in ['l4-bank.json', 'l4-bank-03.json']:
        path = 'research/proof-batches/' + filename
        if not (root / path).exists():
            continue
        problems = read(root, path)['problems']
        ids = [p['id'] for p in problems]
        if len(set(ids)) != len(ids):
            raise ValueError('duplicate proof-batch IDs')
        overlap = set(ids) & bank_problems.keys()
        if overlap:
            # A standalone bank may remain available after incorporation into
            # the master campaign, but only as an identical complete subset.
            if overlap != set(ids) or any(bank_problems[p['id']] != p for p in problems):
                raise ValueError('conflicting proof-batch IDs')
            continue
        bank_problems.update((p['id'], p) for p in problems)
        banks.append(dict(manifest=path, count=len(ids), problem_ids=ids))

    result = dict(schema_version=1, certification='planning_only',
                  policy='Work items specify complete scope closure. They are neither distinct Lean theorems nor a measured remaining theorem count. Existing scopes may partially discharge items after reviewed statement/evidence matching. No item can be marked certified by this builder.',
                  scope='All currently registered operations, groups and native helpers; shared scope census covers discovery of unregistered overloads and public paths.',
                  coverage_counts=report['counts'], counts=dict(sorted(Counter(t['kind'] for t in tasks.values()).items())),
                  total_work_items=len(tasks), existing_exploratory_banks=banks, work_items=list(tasks.values()))
    validate(result, report)
    return result


def validate(catalog, report):
    rows = catalog['work_items']
    idx = {r['id']: r for r in rows}
    if len(idx) != len(rows) or catalog['total_work_items'] != len(rows):
        raise ValueError('duplicate or missing work item')
    if catalog['certification'] != 'planning_only' or any(r['status'] != 'scope_closure_open' for r in rows):
        raise ValueError('catalog is not a certification ledger')
    if dict(Counter(r['kind'] for r in rows)) != catalog['counts']:
        raise ValueError('work-item count mismatch')
    expected = {'shared:' + n for n in SHARED} | {'whole-library:l4'}
    expected |= {'operation:' + r['operation'] + ':' + d for r in report['operation_labels'] for d in DIMENSIONS}
    expected |= {'operation:' + r['operation'] + ':implementation' for r in report['operation_labels'] if r['native_inventory_status'] == 'missing_dedicated'}
    expected |= {'helper:' + h['id'] for h in report['native_helpers']}
    expected |= {'caller:' + h['id'] + ':' + c['source'] for h in report['native_helpers'] for c in h['callers']}
    expected |= {'conditional:' + r['id'] for r in report['conditional_native_obligations']}
    expected |= {'maturity:' + r['operation'] for r in report['maturity_groups']}
    expected |= {'category:' + r['group'] for r in report['implementation_groups']}
    if expected != set(idx):
        raise ValueError('incomplete contract inventory')
    done, active = set(), set()

    def visit(key):
        if key in done:
            return
        if key in active or key not in idx:
            raise ValueError('cyclic or unknown prerequisite: ' + key)
        active.add(key)
        for dep in idx[key]['depends_on']:
            visit(dep)
        active.remove(key)
        done.add(key)

    visit('whole-library:l4')
    if done != set(idx):
        raise ValueError('orphaned obligations not required by final gate')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    catalog = build()
    # Never overwrite previously exported catalogs.
    with args.output.open('x', encoding='utf-8') as f:
        json.dump(catalog, f, indent=2, sort_keys=True)
        f.write('\n')
    print(json.dumps({'total_work_items': catalog['total_work_items'], 'counts': catalog['counts'],
                      'certification': catalog['certification']}, indent=2))


if __name__ == '__main__':
    main()
