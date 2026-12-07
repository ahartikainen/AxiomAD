"""Independent exact/differential checks of the V3 native vector runtime.

Dense expansions are generated only for small tests, never for native execution.
The V2 Python exact-rational interpreter serves as the algebraic oracle.
"""
import json
import math
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from axiomad_v2 import prepare
from check_native import vector
from stan_subset import lower_named
from test_runtime import cases, FIELDS, FIXTURE


def mat(r, m, n, c):
    return ' '.join(map(str, ['mat', r, m, n, *c]))


def program(version, d, p, shapes, ops):
    return '\n'.join([f'AXIOMAD {version}', ' '.join(map(str, ['inputs', d, p, *shapes])), *ops, 'output 0'])


def prod(a, b):
    return a + ',' + b + ',*'


def dot(a, b):
    terms = [prod(u, v) for u, v in zip(a, b)]
    return ','.join(['l:0:1', *[s for t in terms for s in (t, '+')]])


def check(binary):
    rng = random.Random(420026)
    count = exact = 0
    with tempfile.TemporaryDirectory() as td:
        path = Path(td)/'program.axd'

        def compare(native, reference, data, params, inputs, direction, seed,
                    idirection, sdirection, algebraic=True, policy='ordered'):
            nonlocal count, exact
            expected = prepare(reference, data).run(params, inputs, direction, seed,
                                                    idirection, sdirection,
                                                    backend='rational' if algebraic else 'float')
            path.write_text(native, encoding='ascii')
            flat = lambda rows: [x for row in rows for x in row]
            args = [str(binary), policy, str(path), *[vector(a) for a in
                    (data, params, flat(inputs), direction, seed, flat(idirection), sdirection)]]
            got = json.loads(subprocess.check_output(args, text=True, timeout=30))
            for f in FIELDS:
                wanted = getattr(expected, f)
                if len(got[f]) != len(wanted) or not all(
                        math.isclose(a, float(b), abs_tol=1e-8, rel_tol=1e-9)
                        for a, b in zip(got[f], wanted)):
                    raise AssertionError((policy, f, got[f], wanted, native))
            count += 1
            exact += algebraic
            return got['stats']

        # All round-10 input families, including nonlinear operations.
        t = FIXTURE.read_text()
        for policy in ('ordered', 'reassociate'):
            compare(t,t,[1],[2,3],[[1,2]],[1,1],[1],[[0,0]],[0],policy=policy)
            for name,data in cases():
                model=lower_named(name,data); n=len(model.param_names)
                for _ in range(10):
                    x=[rng.uniform(-1,1) for _ in range(n)]
                    dx=[rng.uniform(-1,1) for _ in range(n)]
                    compare(model.text,model.text,model.data,x,[[1]],dx,[1],[[0]],[0],False,policy)

        # Active coefficients in BOTH factors, shared parameter IDs, nonlinear
        # polynomial coefficients, independent seed directions, rectangular and
        # empty shapes. Repeated reads exercise reverse accumulation.
        choices=['l:0:1','l:-1:1','l:2:1','l:1:2','p:0','p:1,p:1,*','d:0,p:0,+','p:2,p:0,*,~']
        def coeffs(n): return [rng.choice(choices) for _ in range(n)]
        for case in range(160):
            kind=case%4
            m,n=rng.randint(1,5),rng.randint(1,5)
            if kind==0:
                m=n
                diag=coeffs(n)
                op=' '.join(map(str,['diag',0,n,*diag]))
                c=[diag[i] if i==j else 'l:0:1' for i in range(m) for j in range(n)]
            elif kind==1:
                c=coeffs(m*n)
                entries=[(i,j,c[i*n+j]) for i in range(m) for j in range(n) if rng.random()<0.35]
                cs={(i,j):v for i,j,v in entries}
                c=[cs.get((i,j),'l:0:1') for i in range(m) for j in range(n)]
                op=' '.join(map(str,['csr',0,m,n,len(entries),*[v for triple in entries for v in triple]]))
            elif kind==2:
                k=rng.randint(0,3)
                u,v=coeffs(m*k),coeffs(k*n)
                c=[dot(u[i*k:(i+1)*k],[v[l*n+j] for l in range(k)]) for i in range(m) for j in range(n)]
                op=' '.join(map(str,['lowrank',0,m,n,k,*u,*v]))
            else:
                ma,na,mb,nb=[rng.randint(1,3) for _ in range(4)]
                m,n=ma*mb,na*nb
                a,b=coeffs(ma*na),coeffs(mb*nb)
                c=[prod(a[i//mb*na+j//nb],b[i%mb*nb+j%nb]) for i in range(m) for j in range(n)]
                op=' '.join(map(str,['kron',0,ma,na,mb,nb,*a,*b]))
            dense=mat(0,m,n,c)
            # Keep the second external input independent, then reuse the result
            # twice in the nonlinear graph. Input shapes are most-recent-first.
            suffix=['add 0 2','unary 0 square','add 0 1','copy 0']
            if case%2==0: suffix.append('sum 0')
            ysize=1 if case%2==0 else m
            native=program(3,1,3,[n,m],[op,*suffix])
            reference=program(2,1,3,[n,m],[dense,*suffix])
            rand=lambda k:[rng.randint(-3,3)/2 for _ in range(k)]
            compare(native,reference,[2],rand(3),[rand(n),rand(m)],rand(3),rand(ysize),[rand(n),rand(m)],rand(ysize))

        # Test default dense and discovered structure with arbitrary data values,
        # including a zero active parameter and changed fixed data.
        for i in range(20):
            n=8
            c=['p:0' if j==k else 'd:0' if j==(k+1)%n else 'l:0:1' for j in range(n) for k in range(n)]
            text=program(2,1,1,[n],[mat(0,n,n,c),'unary 0 square','sum 0'])
            x=[rng.randint(-2,2) for _ in range(n)]
            compare(text,text,[i%3],[i%2],[x],[1],[2],[[1]*n],[1],policy='reassociate')
    print(f'PASS {count} structured/Python comparisons ({exact} exact-rational references)')
    fixture = FIXTURE.parent / 'structured.axd'
    expected = json.loads((fixture.parent / 'structured-expected.json').read_text())
    args = [str(binary), 'ordered', str(fixture), '', '', '1,2,-1,3', '',
            '2,-1,0,1', '0,1,-1,2', '1,0,1,-1']
    got = json.loads(subprocess.check_output(args, text=True, timeout=30))
    for key, field in [('VALUES', 'value'), ('JVP', 'jvp'),
                       ('VJP', 'input_gradient'), ('DVJP', 'input_hvp')]:
        assert got[field] == expected[key], (field, got[field], expected[key])
    print('PASS native execution of Lean-exported fixture and four vectors')

if __name__=='__main__':
    check(Path(sys.argv[1]).resolve())
