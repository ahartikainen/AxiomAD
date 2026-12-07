"""Differential check of a built Rust executable against the Python VM."""
import json
import math
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from axiomad_v2 import prepare
from stan_subset import lower_named
from test_runtime import cases, FIELDS, FIXTURE


def vector(x):
    return ','.join(str(float(v)) for v in x)


def compare(binary):
    rng = random.Random(2026)
    count = 0
    with tempfile.TemporaryDirectory() as td:
        path = Path(td)/'program.axd'
        def check(text,data,params,inputs,direction,seed,idirection,sdirection):
            nonlocal count
            p = prepare(text,data)
            result = p.run(params,inputs,direction,seed,idirection,sdirection)
            path.write_text(text)
            flat = lambda rows: [x for row in rows for x in row]
            args = [str(binary),str(path),*[vector(a) for a in (data,params,flat(inputs),direction,seed,flat(idirection),sdirection)]]
            got = json.loads(subprocess.check_output(args, text=True, timeout=30))
            for f in FIELDS:
                expected = getattr(result,f)
                if len(got[f])!=len(expected) or not all(math.isclose(a,b,abs_tol=1e-8,rel_tol=1e-9) for a,b in zip(got[f],expected)):
                    raise AssertionError((f,got[f],expected))
            count += 1
        check(FIXTURE.read_text(),[1],[2,3],[[1,2]],[1,1],[1],[[0,0]],[0])
        check('AXIOMAD 2\ninputs 0 0 1 2\nmat 1 1 2 l:2:1 l:3:1\nadd 0 1\noutput 0',[],[],[[5],[7,11]],[],[1],[[3],[2,1]],[2])
        check('AXIOMAD 2\ninputs 0 0 0\nmat 0 2 0\nsum 0\noutput 0',[],[],[[]],[],[1],[[]],[0])
        for name,data in cases():
            m=lower_named(name,data); n=len(m.param_names)
            for _ in range(10):
                x=[rng.uniform(-1,1) for i in range(n)]
                d=[rng.uniform(-1,1) for i in range(n)]
                check(m.text,m.data,x,[[1]],d,[1],[[0]],[0])
        path.write_text('AXIOMAD 2\ninputs 0 0 1\nunary 0 inv\noutput 1')
        bad=subprocess.run([str(binary),str(path),'','','0','','1','0','0'],capture_output=True,timeout=30)
        if bad.returncode==0: raise AssertionError('dead invalid guard accepted')
    print(f'PASS {count} native/Python comparisons and invalid-guard rejection')

if __name__=='__main__': compare(Path(sys.argv[1]).resolve())
