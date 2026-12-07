"""Independent exact reference and rejection tests for round 13 operators."""
import json
import math
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from check_native import vector
from structured_reference import prepare_ideal
from test_runtime import FIELDS
from test_mir_extensions import extra_models, MIR
from stan_mir import lower_mir


def check(binary):
    rng = random.Random(130027)
    maxima = {f: 0. for f in FIELDS}
    counts = {name: 0 for name in ('gather_scatter', 'broadcast', 'triangular_solve')}
    with tempfile.TemporaryDirectory() as td:
        path = Path(td)/'program.axd'
        def compare(text, data, params, inputs, direction, seed, idirection, sdirection):
            plan = prepare_ideal(text, data)
            want = plan.run(params, inputs, direction, seed, idirection, sdirection, backend='rational')
            path.write_text(text, encoding='ascii')
            flat = lambda rows: [x for row in rows for x in row]
            args = [str(binary), 'ordered', str(path), *[vector(a) for a in (data, params, flat(inputs), direction, seed, flat(idirection), sdirection)]]
            got = json.loads(subprocess.check_output(args, text=True, timeout=30))
            for field in FIELDS:
                expect = getattr(want, field)
                assert len(got[field]) == len(expect), field
                for a, b in zip(got[field], expect, strict=True):
                    assert math.isclose(a, float(b), abs_tol=1e-8, rel_tol=1e-10), (field, a, b, text)
                    maxima[field] = max(maxima[field], abs(a-float(b)))
        rand = lambda n: [rng.randrange(-5, 6)/4 for _ in range(n)]
        for k in range(80):
            n = rng.randrange(1, 9); m = rng.randrange(0, 12); p = rng.randrange(1, 9)
            gather = 'gather 0' + ''.join(f' {rng.randrange(n)}' for _ in range(m))
            scatter = f'scatter 0 {p}' + ''.join(f' {rng.randrange(p)}' for _ in range(m))
            text = '\n'.join(['AXIOMAD 3', f'inputs 0 0 {n}', gather, 'unary 0 square', scatter, 'output 0'])
            compare(text, [], [], [rand(n)], [], rand(p), [rand(n)], rand(p))
            counts['gather_scatter'] += 1
            text = f'AXIOMAD 3\ninputs 0 0 1\nbroadcast 0 {m}\nunary 0 square\noutput 0'
            compare(text, [], [], [rand(1)], [], rand(m), [rand(1)], rand(m))
            counts['broadcast'] += 1
        for k in range(120):
            n = rng.randrange(0, 8); side = 'lower' if k%2==0 else 'upper'
            cs = []
            for i in range(n):
                for j in (range(i+1) if side=='lower' else range(i,n)):
                    cs.append(rng.choice(['p:0', 'p:1', 'l:2:1']) if i==j else rng.choice(['p:2','l:1:2','p:0,p:2,*','l:0:1','d:0']))
            # Nonzero diagonals, small rational coefficients, shared parameters.
            q = [rng.choice([0.5, 1., 2.]), rng.choice([1., -2., 4.]), rng.randrange(-4,5)/8]
            text = f'AXIOMAD 3\ninputs 1 3 {n}\ntrisolve 0 {n} {side}' + ''.join(' '+c for c in cs) + '\nunary 0 square\noutput 0'
            compare(text, [0.25], q, [rand(n)], rand(3), rand(n), [rand(n)], rand(n))
            counts['triangular_solve'] += 1
        for name,data in extra_models():
            model=lower_mir((MIR/(name+'.sexp')).read_text(),data); n=len(model.param_names)
            for _ in range(20):
                # Float oracle + separate analytic gradient test in unit suite.
                q=rand(n); d=rand(n)
                plan=model.prepare(); want=plan.run(q,[[1]],d)
                path.write_text(model.text,encoding='ascii')
                args=[str(binary),'ordered',str(path),*[vector(a) for a in (model.data,q,[1],d,[1],[0],[0])]]
                got=json.loads(subprocess.check_output(args,text=True,timeout=30))
                for field in FIELDS:
                    assert all(math.isclose(a,b,abs_tol=1e-8,rel_tol=1e-10) for a,b in zip(got[field],getattr(want,field),strict=True)),(name,field)
            print('PASS 20 native/MIR comparisons',name)
    print('PASS', json.dumps(counts, sort_keys=True))
    print('MAX absolute discrepancy', json.dumps(maxima, sort_keys=True))


if __name__ == '__main__':
    check(Path(sys.argv[1]).resolve())
