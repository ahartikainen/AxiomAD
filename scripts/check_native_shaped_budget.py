#!/usr/bin/env python3
"""Independent shaped request, checked native V4 probe, and exact-rational oracle.

The Rust probe and reference trace producer are untrusted. Lean independently
normalizes the requested graph and verifies each projected observed word.
Run with the proof build's LEAN_PATH, Python >= 3.13, and the compiled probe.
"""
import argparse
import copy
import json
import subprocess
from fractions import Fraction as Q
from pathlib import Path

from check_native_graph_budget import dump, exact_targets, floating, produce, word

ROOT = Path(__file__).resolve().parents[1]


def group(values, direction=None, vector=False):
    return {'shape': int(vector), 'words': [word(v) for v in values],
            'active': direction is not None, 'direction': [] if direction is None else [word(v) for v in direction]}


def request(inputs, ops, output=None, literals=()):
    return {'inputs': inputs, 'literals': list(literals), 'ops': ops,
            'output': len(inputs)+len(ops)-1 if output is None else output,
            'toleranceNum': 1, 'toleranceDen': 10**8}


def encode(r, reuse):
    fields = [len(r['inputs']), len(r['literals']), len(r['ops']), r['output'], int(reuse)]
    for g in r['inputs']:
        fields += [g['shape'], len(g['words']), int(g['active']), *g['words'], *g['direction']]
    for g in r['literals']:
        fields += [g['shape'], len(g['words']), *g['words']]
    for op in r['ops']:
        fields += op
    return ' '.join(map(str, fields))


def independent_targets(r):
    """Independent scalarization and second-order rational jet oracle.

    This deliberately does not use any compiler-produced normalized tape,
    result register, or active-coordinate projection.
    """
    xs, ds, active, groups, literals = [], [], [], [], []
    for i, g in enumerate(r['inputs'] + r['literals']):
        start = len(xs)
        n = len(g['words'])
        slot = (g['shape'], list(range(start, start+n)))
        if i < len(r['inputs']):
            groups.append(slot)
        else:
            literals.append(slot)
        xs.extend(g['words'])
        ds.extend(g['direction'] if g['active'] else [word(0.)]*n)
        if g['active']:
            active.extend(slot[1])
    z = len(xs)
    xs.append(word(0.)); ds.append(word(0.))
    tape = []

    def emit(op, a, b=z, c=z):
        i = len(xs)+len(tape)
        tape.append([op,a,b,c])
        return i

    for tag,a,b in r['ops']:
        if tag == 0:
            result = literals[a]
        else:
            shape, lanes = groups[a]
            if tag in (1,2,3):
                sb, lb = groups[b]
                assert shape == sb and len(lanes) == len(lb)
                result = (shape,[emit(tag+2,u,v) for u,v in zip(lanes,lb)])
            elif tag == 4:
                assert shape == 0 and len(lanes) == 1
                sb, lb = groups[b]
                result = (sb,[emit(5,lanes[0],v) for v in lb])
            elif tag == 5:
                v = z
                for lane in lanes:
                    v = emit(3,v,lane)
                result = (0,[v])
            else:
                op = {6:0,7:1,8:2,9:6,10:7,11:8}[tag]
                args = (lanes+[z,z])[:3]
                result = (0,[emit(op,*args)])
        groups.append(result)
    shape, lanes = groups[r['output']]
    assert shape == 0 and len(lanes) == 1
    exact = exact_targets({'inputs':xs,'directions':ds,'graph':tape,'output':lanes[0]})
    return [exact[0], *[exact[2+j] for j in active], *[exact[2+len(xs)+j] for j in active]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('probe', type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    adapter = ROOT / 'scripts/NativeSweepBudgetCheck.lean'

    def run(mode, *paths):
        cmd = ['lean', '-j1', '-DwarningAsError=true', '--run', str(adapter), mode, *map(str, paths)]
        return json.loads(subprocess.check_output(cmd, text=True, timeout=600))

    a, b = group([4.], [0.5]), group([2.], [-1.])
    v = group([4., 2.], [0.5, -1.], vector=True)
    w = group([3., 1.], vector=True)
    requests = [request([a], [[op, 0, 0]]) for op in (6, 7, 8, 10)]
    requests += [request([a,b], [[op, 0, 1]]) for op in (1,2,3,4)]
    # explicit rows: vector reduction, vector-scale, inactive input, repeated
    # operands, scalar vs vector(1), and literal lanes with zero direction.
    requests += [request([v], [[9, 0, 0]]),
                 request([group([4., 2., -1.], [0.5, -1., 2.], vector=True)], [[11, 0, 0]])]
    requests += [request([v,w], [[op,0,1],[5,2,0]]) for op in (1,2,3)]
    requests += [request([a,v], [[4,0,1],[5,2,0]]),
                 request([v], [[3,0,0],[5,1,0]]),
                 request([v], [[0,0,0],[3,0,1],[5,2,0]], literals=[w]),
                 request([group([2.], [1.], vector=True)], [[5,0,0]]),
                 request([a,b], [], output=1)]
    # Both allocation policies must produce results admitted by the same oracle.
    requests = [copy.deepcopy(r) for r in requests for _ in range(2)]
    labels = [f'valid-{i//2}-reuse-{i%2}' for i in range(len(requests))]
    rq = out/'compile-requests.json'
    dump(rq, requests)
    programs = run('compile-shaped', rq)
    dump(out/'compiled-programs.json', programs)
    if len(programs) != len(requests) or not all(p['accepted'] for p in programs):
        raise ValueError(f'compiler rejected: {[i for i,p in enumerate(programs) if not p["accepted"]]}')
    native_input = '\n'.join(encode(r,i%2) for i,r in enumerate(requests))+'\n'
    (out/'native-input.txt').write_text(native_input)
    native_output = subprocess.check_output([str(args.probe.resolve())], input=native_input, text=True, timeout=120)
    (out/'native-output.txt').write_text(native_output)
    lines = [list(map(int,l.split())) for l in native_output.splitlines()]
    if len(lines) != len(programs) or not all(l and l[0] == 1 for l in lines):
        raise ValueError(f'native rejection: {[i for i,l in enumerate(lines) if not l or l[0] != 1]}')
    candidates = [{**produce(p), 'observed': l[1:]} for p,l in zip(programs,lines)]
    accepted = [True]*len(candidates)
    mutations = []
    r,c = copy.deepcopy(requests[0]),copy.deepcopy(candidates[0])
    c['observed'][0] = word(500.)
    mutations.append(('wrong-observed-value',r,c))
    c = copy.deepcopy(candidates[0]); c['observed'][0] = word(float('inf'))
    mutations.append(('nonfinite-observed',r,c))
    c = copy.deepcopy(candidates[0]); c['observed'].pop()
    mutations.append(('missing-observed-coordinate',r,c))
    r,c = copy.deepcopy(requests[8]),copy.deepcopy(candidates[8]); c['observed'][0],c['observed'][1] = c['observed'][1],c['observed'][0]
    mutations.append(('observed-order',r,c))
    r,c = copy.deepcopy(requests[0]),copy.deepcopy(candidates[0]); r['inputs'][0]['words'][0] = word(8.)
    mutations.append(('different-request-input',r,c))
    r,c = copy.deepcopy(requests[0]),copy.deepcopy(candidates[0]); r['inputs'][0]['direction'][0] = word(8.)
    mutations.append(('different-request-direction',r,c))
    r,c = copy.deepcopy(requests[0]),copy.deepcopy(candidates[0]); r['ops'][0][0] = 7
    mutations.append(('different-request-graph',r,c))
    r,c = copy.deepcopy(requests[0]),copy.deepcopy(candidates[0]); r['inputs'][0]['shape'] = 1
    mutations.append(('wrong-shape-vector-one',r,c))
    r,c = copy.deepcopy(requests[0]),copy.deepcopy(candidates[0]); r['toleranceNum'] = 0
    mutations.append(('zero-tolerance',r,c))
    r,c = copy.deepcopy(requests[0]),copy.deepcopy(candidates[0]); c['actual'][0] ^= 1
    mutations.append(('corrupt-reference-output',r,c))
    for name,r,c in mutations:
        labels.append(name);requests.append(r);candidates.append(c);accepted.append(False)
    rq,cq = out/'check-requests.json',out/'candidates.json'
    dump(rq,requests);dump(cq,candidates)
    results = run('check-shaped',rq,cq)
    dump(out/'results.json',results)
    checked = 0
    if len(results) != len(labels): raise ValueError('wrong result count')
    for i,(label,r,c,result,accept) in enumerate(zip(labels,requests,candidates,results,accepted)):
        if result['accepted'] != accept: raise ValueError(f'wrong decision: {label}')
        if not accept: continue
        p = programs[i]
        exact = independent_targets(r)
        radii = [Q(int(a),int(b)) for a,b in result['radii']]
        if len(radii) != len(c['observed']) or len(radii) != len(p['projection']): raise ValueError('wrong radius count')
        if len(exact) != len(radii): raise ValueError('independent coordinate count mismatch')
        for target,w,radius in zip(exact,c['observed'],radii):
            if not abs(Q.from_float(floating(w))-target) <= radius <= Q(r['toleranceNum'],r['toleranceDen']):
                raise ValueError(f'bad bound: {label}')
            checked += 1
    summary = {'fixtures':len(labels),'accepted':sum(accepted),'rejected':accepted.count(False),'exact_native_output_bounds_checked':checked,'labels':labels}
    dump(out/'summary.json',summary);print(json.dumps(summary))


if __name__ == '__main__':
    main()
