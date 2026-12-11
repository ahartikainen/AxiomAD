#!/usr/bin/env python3
"""Map every reviewed closure contract to supporting proofs and open work.

This never upgrades maturity. A local chart, a conditional derivative, or a
helper theorem is supporting evidence, not proof of an entire native API.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
BASE = 'research/proof-batches/'


def load(root, name):
    return json.loads((root / (BASE + name)).read_text(encoding='utf-8'))


# These are supporting links, not claims of complete overload coverage. The
# local native policy may itself still be unresolved.
ALIASES = {
    'Divide__': ['local-div-policy','positive-interval-division-error','bank2-positive-quotient-error'],
    'EltDivide__': ['local-div-policy','positive-interval-division-error'],
    'divide': ['local-div-policy','positive-interval-division-error'],
    'EltTimes__': ['pair-mul-policy','local-mul-policy','error-mul'],
    'multiply': ['pair-mul-policy','bank-mm-jvp-expansion','bank-mm-full-pullback'],
    'Times__': ['pair-mul-policy','bank-mm-jvp-expansion','bank-mm-full-pullback'],
    'Minus__': ['local-sub-policy','error-sub'],
    'subtract': ['local-sub-policy','error-sub'],
    'PMinus__': ['local-neg-policy'],
    'neg': ['local-neg-policy'],
    'PPlus__': [],  # existing unary-plus reference case, not a new alias theorem
    'Plus__': ['local-add-policy','error-add'],
    'add': ['local-add-policy','error-add'],
    'Transpose__': ['bank3-transpose-inverse-address','bank-mm-transpose-product'],
    'transpose': ['bank3-transpose-inverse-address','bank-mm-transpose-product'],
    'append_col': ['bank3-append-column-address-left','bank3-append-column-address-right','bank3-append-column-same-row-disjoint'],
    'dot_product': ['error-dot-products','bank-ordered-dot-jet'],
    'exp': ['bank-exp-range-reduction','bank-exp-approx-composition'],
    'fixed_data_folding': ['bank4-eager-dead-elimination-iff','bank4-fold-immutable-value','bank4-fold-failed-fallback'],
    'fma': ['local-fma-policy','word-fma-policy','error-rounded-fma'],
    'inv': ['local-reciprocal-policy','bank2-reciprocal-slope-error','bank2-reciprocal-curvature-error'],
    'inv_logit': ['bank-sigmoid-range','bank2-sigmoid-curvature-error'],
    'sigmoid': ['bank-sigmoid-range','bank2-sigmoid-curvature-error'],
    'log': ['bank-log-positive-factor','bank-log-reconstruct-error'],
    'log1p_exp': ['bank-softplus-stable-branches','bank2-softplus-positive-branch'],
    'softplus': ['bank-softplus-stable-branches','bank2-softplus-positive-branch'],
    'poisson_log_lpmf': ['poisson-log-score-error','poisson-log-curvature-error','bank2-poisson-lograte-curvature'],
    'simd_lanes': ['bank3-dual-packet-cover','bank3-dual-packet-byte-bound','bank3-dual-packet-nonalias'],
    'sqrt': ['local-sqrt-policy','word-sqrt-policy'],
    'square': ['local-square-policy','error-square'],
    'sum': ['bank-ordered-sum-correct','error-finite-sum'],
}


def catalog(root):
    spec = importlib.util.spec_from_file_location('master_backlog', root / (BASE + 'l4-master/build.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.build(root)


def stage(row):
    kind = row['kind']
    if kind == 'implementation_gap':
        return 'implementation_required'
    if kind in ('native_helper_closure','caller_file_contract','conditional_native_contract'):
        return 'native_correspondence_required'
    if kind.endswith('_gate'):
        return 'certification_blocked'
    if kind == 'operation_contract':
        return {'spec':'specification_review_required','lowering':'native_correspondence_required',
                'admission':'native_correspondence_required','derivatives':'reference_and_native_derivatives_required',
                'numerical':'numerical_provider_or_trace_proof_required','certify':'certification_blocked'}[row['dimension']]
    return 'shared_contract_required'


def build(root=ROOT):
    c = catalog(root)
    manifest = load(root, 'l4-bank.json')
    problems = {p['id']:p for p in manifest['problems']}
    if len(problems) != len(manifest['problems']):
        raise ValueError('duplicate campaign problem')
    rows = {r['id']:r for r in c['work_items']}
    op_labels = {r['target'] for r in rows.values() if r.get('dimension') == 'spec'}
    by_label = defaultdict(set)
    by_contract = defaultdict(set)
    indexed = set()
    for name in ('l4-campaign-jets-index.json','l4-campaign-structure-index.json'):
        for entry in load(root,name)['targets']:
            pid = entry['id']
            if pid in indexed or pid not in problems:
                raise ValueError('duplicate or absent new proof: '+pid)
            indexed.add(pid)
            for label in entry['labels']:
                if label not in op_labels:
                    raise ValueError('unknown operation: '+label)
                by_label[label].add(pid)
            for work in entry['work_items']:
                by_contract[work].add(pid)
    for label, pids in ALIASES.items():
        if label not in op_labels:
            raise ValueError('stale operation alias: '+label)
        by_label[label].update(pids)
    # Bank04 already records specific shared closure references.
    for entry in load(root,'l4-bank-04-index.json')['targets']:
        by_contract[entry['work_item']].add(entry['id'])
    # Link only anchors that identify registered extracted native helpers. The
    # caller file itself still requires reviewed call-site refinement.
    for entry in load(root,'l4-bank-03-index.json')['targets']:
        for anchor in entry.get('native_source',[]):
            if anchor['path'].endswith('/native_guards.rs'):
                helper = 'helper:native_guards.'+anchor['symbol_or_anchor']
                if helper in rows:
                    by_contract[helper].add(entry['id'])
    for label in op_labels:
        if not by_label[label] and not rows['operation:'+label+':spec'].get('reference_cases'):
            raise ValueError('operation without supporting reference: '+label)
        # Do not silently link a local reference lemma as an admission or
        # native-provider certificate. Contextual links are kept separately.
        for dimension in ('spec','derivatives'):
            by_contract['operation:'+label+':'+dimension].update(by_label[label])
    for work,pids in by_contract.items():
        if work not in rows or not pids <= problems.keys():
            raise ValueError('unknown contract or supporting proof: '+work+' '+str(pids-problems.keys()))
    result_rows=[]
    for key,row in rows.items():
        links=sorted(by_contract[key])
        result_rows.append(dict(row, readiness=stage(row), supporting_problem_ids=links,
            evidence_scope='support_only_not_closure',
            next_required_evidence=row['contract']))
    result = dict(schema_version=1, certification='planning_only', integrity_status='passed',
                  policy='Full scope-closure plan. All items remain open. Local reference candidates, conditional primitive contracts and existing helper theorems do not discharge native or whole-group L4.',
                  total_work_items=len(result_rows), operation_labels=len(op_labels),
                  operation_labels_with_new_or_prior_batch_support=sum(bool(by_label[x]) for x in op_labels),
                  operation_labels_with_reference_case_only=sorted(x for x in op_labels if not by_label[x]),
                  executable_targets=len(problems), lean_targets=sum(p.get('kind','lean')=='lean' for p in problems.values()),
                  executable_checks=sum(p.get('kind')=='command' for p in problems.values()),
                  new_indexed_targets=len(indexed), readiness_counts=dict(sorted(Counter(r['readiness'] for r in result_rows).items())),
                  work_items=result_rows)
    validate(result,c,problems)
    return result


def validate(report, catalog, problems):
    rows=report['work_items']
    if report['certification']!='planning_only' or any(r['status']!='scope_closure_open' for r in rows):
        raise ValueError('not a certification ledger')
    if len(rows)!=report['total_work_items'] or len(rows)!=catalog['total_work_items'] or {r['id'] for r in rows}!={r['id'] for r in catalog['work_items']}:
        raise ValueError('incomplete contract inventory')
    if Counter(r['readiness'] for r in rows)!=report['readiness_counts']:
        raise ValueError('readiness count mismatch')
    for r in rows:
        if r['readiness']!=stage(r) or r['evidence_scope']!='support_only_not_closure':
            raise ValueError('unsupported readiness claim: '+r['id'])
        if not set(r['supporting_problem_ids'])<=problems.keys():
            raise ValueError('unknown supporting proof: '+r['id'])
        if r.get('dimension')=='spec' and not (r['supporting_problem_ids'] or r.get('reference_cases')):
            raise ValueError('missing operation reference: '+r['id'])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, required=True)
    args=p.parse_args()
    result=build()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('x',encoding='utf-8') as f:
        json.dump(result,f,ensure_ascii=False,indent=2,sort_keys=True)
        f.write('\n')
    print(json.dumps({k:v for k,v in result.items() if k!='work_items'},indent=2))

if __name__=='__main__':main()
