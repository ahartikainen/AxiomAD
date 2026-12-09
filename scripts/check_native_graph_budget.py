#!/usr/bin/env python3
"""Exercise the reference compiler/checker with independent exact AD fixtures.

Run after the native proof build with its LEAN_PATH. The Python producer is
not trusted by the Lean checker; the fixture oracle is not a general proof.
"""
import argparse
import copy
import json
import math
import struct
import subprocess
from fractions import Fraction as Q
from pathlib import Path

from check_native_budget_fixture import expected_radii

ROOT = Path(__file__).resolve().parents[1]


def word(x):
    return struct.unpack('>Q', struct.pack('>d', x))[0]


def floating(w):
    return struct.unpack('>d', struct.pack('>Q', w))[0]


def raw(op, a, b, c):
    return (
        lambda: -a, lambda: a*a, lambda: 1/a, lambda: a+b,
        lambda: a-b, lambda: a*b, lambda: a/b, lambda: math.sqrt(a),
        lambda: math.fma(a, b, c),
    )[op]()


def produce(program):
    candidate = {k: copy.deepcopy(program[k]) for k in ('expected', 'rows', 'indices')}
    values = list(map(floating, candidate['expected']))
    for op, a, b, c in candidate['rows']:
        values.append(raw(op, values[a], values[b], values[c]))
    candidate['words'] = list(map(word, values))
    candidate['actual'] = [candidate['words'][i] for i in candidate['indices']]
    return candidate


def sqrt_exact(x):
    r = Q(math.isqrt(x.numerator), math.isqrt(x.denominator))
    if r*r != x:
        raise ValueError('fixture root is not rational')
    return r


def local(op, a, b, c):
    """Independent value, partials and symmetric Hessian for rational fixtures."""
    z, o = Q(0), Q(1)
    if op == 0:
        return -a, (-o, z, z), (z, z, z, z, z, z)
    if op == 1:
        return a*a, (2*a, z, z), (2*o, z, z, z, z, z)
    if op == 2:
        return 1/a, (-1/a**2, z, z), (2/a**3, z, z, z, z, z)
    if op in (3, 4):
        sign = o if op == 3 else -o
        return a+sign*b, (o, sign, z), (z, z, z, z, z, z)
    if op in (5, 8):
        sign = o if op == 8 else z
        return a*b+sign*c, (b, a, sign), (z, o, z, z, z, z)
    if op == 6:
        return a/b, (1/b, -a/b**2, z), (z, -1/b**2, z, 2*a/b**3, z, z)
    if op == 7:
        s = sqrt_exact(a)
        return s, (1/(2*s), z, z), (-1/(4*s**3), z, z, z, z, z)
    raise ValueError('unknown primitive')


def exact_targets(request):
    """Forward second-order jets, independent of the Lean reverse traversal."""
    x = [Q.from_float(floating(w)) for w in request['inputs']]
    d = [Q.from_float(floating(w)) for w in request['directions']]
    n = len(x)
    jets = [(v, d[i], [Q(i == j) for j in range(n)], [Q(0)]*n) for i, v in enumerate(x)]
    for op, ia, ib, ic in request['graph']:
        args = [jets[i] for i in (ia, ib, ic)]
        val, g, (h00, h01, h02, h11, h12, h22) = local(op, *(a[0] for a in args))
        h = [[h00, h01, h02], [h01, h11, h12], [h02, h12, h22]]
        dt = sum(g[i]*args[i][1] for i in range(3))
        grad = [sum(g[i]*args[i][2][j] for i in range(3)) for j in range(n)]
        hvp = [sum(g[i]*args[i][3][j] for i in range(3)) +
               sum(h[i][k]*args[k][1]*args[i][2][j] for i in range(3) for k in range(3))
               for j in range(n)]
        jets.append((val, dt, grad, hvp))
    v, dt, g, h = jets[request['output']]
    return [v, dt, *g, *h]


def dump(path, obj):
    path.write_text(json.dumps(obj, indent=2)+'\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--sweep', action='store_true', help='Use the direct shared-register compiler')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    adapter = ROOT / ('scripts/NativeSweepBudgetCheck.lean' if args.sweep else 'scripts/NativeGraphBudgetCheck.lean')

    def run(mode, *paths):
        cmd = ['lean', '-j1', '-DwarningAsError=true', '--run', str(adapter), mode, *map(str, paths)]
        return json.loads(subprocess.check_output(cmd, text=True, timeout=600))

    def request(rows, output=None):
        return {'inputs': [word(4.0), word(2.0)], 'directions': [word(0.5), word(-1.0)],
                'graph': rows, 'output': len(rows)+1 if output is None else output}

    requests = [request([[op, 0, 1, 0]]) for op in range(9)]
    requests += [request([[5, 0, 0, 0], [8, 2, 1, 2]]), request([], 1),
                 request([[1, 0, 0, 0], [6, 2, 1, 0]]), request([[6, 1, 0, 1], [1, 2, 2, 2]])]
    if args.sweep:
        # Longer chains, fan-out and repeated register aliases.
        requests += [request([[3, 0, 1, 0]] + [[5, i, 1, 0] for i in range(2, n+1)]) for n in (4, 8, 16, 24)]
        requests += [request([[5, 0, 1, 0], [3, 2, 2, 0], [4, 3, 2, 0], [8, 4, 4, 3]]),
                     request([[7, 0, 1, 0], [2, 2, 0, 0], [6, 1, 3, 0], [1, 4, 0, 0]])]
    rp = out / 'compile-requests.json'
    dump(rp, requests)
    programs = run('compile', rp)
    dump(out / 'compiled-programs.json', programs)
    if len(programs) != len(requests) or not all(p['accepted'] for p in programs):
        raise ValueError('unexpected compiler rejection')
    candidates = [produce(p) for p in programs]
    labels = [f'valid-{i}' for i in range(len(candidates))]
    accepted = [True]*len(candidates)
    # All mutations are against a separately retained original request.
    base = 3  # addition; change to subtraction and regenerate a valid raw trace.
    wrong = copy.deepcopy(programs[base])
    wrong['rows'][0][0] = 4
    mutations = {'different-program': produce(wrong)}
    wrong = copy.deepcopy(programs[base])
    wrong['expected'][0] = word(8.0)
    mutations['different-input'] = produce(wrong)
    wrong = copy.deepcopy(programs[base])
    wrong['expected'][2] = word(1.0)
    mutations['different-direction'] = produce(wrong)
    wrong = copy.deepcopy(programs[base])
    wrong['indices'][0], wrong['indices'][1] = wrong['indices'][1], wrong['indices'][0]
    mutations['different-output-order'] = produce(wrong)
    wrong = copy.deepcopy(candidates[base])
    wrong['words'][-1] ^= 1
    mutations['corrupt-word'] = wrong
    wrong = copy.deepcopy(candidates[base])
    wrong['actual'][0] ^= 1
    mutations['corrupt-output'] = wrong
    for name, cand in mutations.items():
        requests.append(copy.deepcopy(requests[base]))
        candidates.append(cand)
        labels.append(name)
        accepted.append(False)
    rq, cq = out / 'check-requests.json', out / 'candidates.json'
    dump(rq, requests)
    dump(cq, candidates)
    results = run('check', rq, cq)
    dump(out / 'results.json', results)
    checked = 0
    if len(results) != len(labels):
        raise ValueError('wrong result count')
    for label, request_, candidate, result, accept in zip(labels, requests, candidates, results, accepted):
        if result['accepted'] != accept:
            raise ValueError(f'wrong decision: {label}')
        if not accept:
            if label.startswith('different-'):
                # The earlier raw trace checker should accept these internally consistent traces.
                if expected_radii({**candidate, 'inputs': candidate['expected'], 'outputs': candidate['actual']}) is None:
                    raise ValueError(f'mutation was not internally valid: {label}')
            continue
        radii = [Q(int(a), int(b)) for a, b in result['radii']]
        ref = expected_radii({**candidate, 'inputs': candidate['expected'], 'outputs': candidate['actual']})
        if radii != ref:
            raise ValueError(f'radius mismatch: {label}')
        for reg, actual, target in zip(candidate['indices'], candidate['actual'], exact_targets(request_)):
            if abs(Q.from_float(floating(actual))-target) > radii[reg]:
                raise ValueError(f'output bound failed: {label}')
            checked += 1
    summary = {'fixtures': len(labels), 'accepted': sum(accepted), 'rejected': accepted.count(False),
               'exact_output_bounds_checked': checked, 'labels': labels}
    dump(out / 'summary.json', summary)
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
