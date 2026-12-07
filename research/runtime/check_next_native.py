"""Round-12 native comparisons, including actual MIR and certificate fallback."""
import json
import math
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from check_native import vector
from native_certificate import certified_run
from stan_mir import lower_mir
from structured_reference import prepare_ideal
from test_runtime import FIELDS
from test_stan_mir import MIR, models


def check(binary):
    rng=random.Random(120026)
    maxima={f:0. for f in FIELDS}
    packed=mir=0
    with tempfile.TemporaryDirectory() as td:
        path=Path(td)/'program.axd'
        def compare(text,data,params,inputs,direction,seed,idirection,sdirection,backend):
            plan=prepare_ideal(text,data)
            want=plan.run(params,inputs,direction,seed,idirection,sdirection,backend=backend)
            path.write_text(text,encoding='ascii')
            flat=lambda x:[v for row in x for v in row]
            args=[str(binary),'ordered',str(path),*[vector(a) for a in (data,params,flat(inputs),direction,seed,flat(idirection),sdirection)]]
            got=json.loads(subprocess.check_output(args,text=True,timeout=30))
            for f in FIELDS:
                expected=getattr(want,f)
                assert len(got[f])==len(expected),(f,got[f],expected)
                for a,b in zip(got[f],expected,strict=True):
                    assert math.isclose(a,float(b),abs_tol=1e-8,rel_tol=1e-9),(f,a,b,text)
                    maxima[f]=max(maxima[f],abs(a-float(b)))
        c=lambda n:[rng.choice(['l:0:1','l:-1:1','l:2:1','p:0','p:1,p:0,*','p:2,p:2,+','d:0']) for _ in range(n)]
        rand=lambda n:[rng.randrange(-5,6)/4 for _ in range(n)]
        for i in range(120):
            m,n=rng.randrange(0,6),rng.randrange(0,6)
            k=i%4
            if k==0:
                lo,hi=rng.randrange(0,4),rng.randrange(0,4)
                count=sum(min(n,j+hi+1)-min(n,max(0,j-lo)) for j in range(m))
                fields=['band',0,m,n,lo,hi,*c(count)]
            elif k==1:
                m=n; fields=['tri',0,n,rng.choice(['upper','lower']),*c(n*(n+1)//2)]
            elif k==2:
                blocks=[(rng.randrange(1,4),rng.randrange(1,4)) for _ in range(rng.randrange(0,4))]
                m=sum(a for a,b in blocks); n=sum(b for a,b in blocks)
                fields=['block',0,len(blocks),*[x for b in blocks for x in b],*c(sum(a*b for a,b in blocks))]
            else:
                o,inner=rng.randrange(1,4),rng.randrange(1,9)
                fields=['batchmat',0,m,n,o,inner,*c(m*n)];m*=o*inner;n*=o*inner
            text='\n'.join(['AXIOMAD 3',f'inputs 1 3 {n} {m}',' '.join(map(str,fields)),'add 0 2','unary 0 square','add 0 1','output 0'])
            compare(text,[2],rand(3),[rand(n),rand(m)],rand(3),rand(m),[rand(n),rand(m)],rand(m),'rational');packed+=1
        for name,data in models():
            model=lower_mir((MIR/(name+'.sexp')).read_text(),data);n=len(model.param_names)
            for _ in range(20):
                x=[rng.uniform(-1,1) for _ in range(n)];d=[rng.uniform(-1,1) for _ in range(n)]
                compare(model.text,model.data,x,[[1]],d,[1],[[0]],[0],'float');mir+=1
            policy,result,attempts=certified_run(binary,model.text,model.data,[0.25]*n,[[1.]], [0.125]*n,[1.],[[0.]],[0.],tolerance=1e-8)
            assert policy is not None,(name,attempts)
            print('PASS MIR point certificate',name,policy,float(attempts[-1][1].max_error))
    print(f'PASS {packed} exact-rational packed/batched comparisons and {mir} MIR native/reference comparisons')
    print('MAX absolute discrepancy',json.dumps(maxima,sort_keys=True))
    text='AXIOMAD 3\ninputs 0 0 8\nmat 0 8 8 '+' '.join(['l:3:1']*64)+'\noutput 0'
    args=(binary,text,[],[],[[1e16,1.,-1e16,0,0,0,0,0]],[],[1]*8,[[0]*8],[0]*8)
    policy,result,attempts=certified_run(*args,tolerance=1.)
    assert policy=='ordered' and result['value']==[4.]*8
    assert attempts[0][1].max_error==3 and not attempts[0][1].accepted and attempts[1][1].max_error==1
    assert certified_run(*args,tolerance=0.5)[0] is None
    print('PASS certificate rejects reassociation (error 3), accepts ordered (error 1) at tolerance 1; rejects both at 0.5')


if __name__=='__main__': check(Path(sys.argv[1]).resolve())
