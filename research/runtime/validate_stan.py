"""Optional independent Torch AD comparison and diagnostic performance run.

Usage: python research/runtime/validate_stan.py /path/to/stan_sources --output report.json
Source directory must contain the three exactly allowlisted .stan files.
Requires torch; no dependency on Stan compilation for numerical comparisons.
"""
import argparse
import json
import math
from pathlib import Path
import platform
import random
import statistics
import time

import torch

from axiomad_v2 import prepare
from stan_subset import translate
from test_runtime import cases


def make_target(name,data):
    tensor=lambda v: torch.tensor(v,dtype=torch.float64)
    y=tensor(data['y'])
    if name=='blr':
        x=tensor(data['X']); n,d=data['N'],data['D']
        def f(p):
            beta,z=p[:d],p[d]; s=z.exp()
            return -(beta.square().sum()+s.square())/200-((y-x@beta)/s).square().sum()/2-(n-1)*z
        return f
    j=data['J']; sig=tensor(data['sigma'])
    def f(p):
        x,mu,z=p[:j],p[j],p[j+1]; t=z.exp()
        prior=-mu.square()/50-torch.log1p(t.square()/25)+z
        if name=='eight_schools_centered':
            prior=prior-((x-mu)/t).square().sum()/2-j*z
            theta=x
        else:
            prior=prior-x.square().sum()/2; theta=mu+t*x
        return prior-((y-theta)/sig).square().sum()/2
    return f


def torch_run(f,x,d):
    p=torch.tensor(x,dtype=torch.float64,requires_grad=True)
    v=torch.tensor(d,dtype=torch.float64)
    val=f(p); g,=torch.autograd.grad(val,p,create_graph=True)
    j=(g*v).sum(); hv,=torch.autograd.grad(j,p)
    return ((val.item(),),(j.item(),),tuple(g.tolist()),tuple(hv.tolist()))


def median_time(fn,reps=10):
    fn(); times=[]
    for _ in range(reps):
        t=time.perf_counter(); fn(); times.append(time.perf_counter()-t)
    return statistics.median(times)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sources',type=Path); parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args(); torch.set_num_threads(1); rng=random.Random(310)
    report={'platform':platform.platform(),'python':platform.python_version(),'torch':torch.__version__,
            'timings':'median of 10 warm evaluations, single Torch thread, preparation excluded from evaluation',
            'data':'eight-school illustrative fixture; BLR synthetic N=100,D=8; not posterior draws', 'models':[]}
    for name,data in cases(100,8):
        source=(args.sources/(name+'.stan')).read_bytes(); m=translate(source,data); p=m.prepare()
        f=make_target(name,data); n=len(m.param_names); maxima=[0.0]*4
        for _ in range(20):
            x=[rng.uniform(-1,1) for _ in range(n)]; d=[rng.uniform(-1,1) for _ in range(n)]
            actual=p.run(x,[[1]],d); expected=torch_run(f,x,d)
            for i,(a,b) in enumerate(zip((actual.value,actual.jvp,actual.gradient,actual.hvp),expected)):
                if len(a)!=len(b) or not all(math.isclose(u,v,rel_tol=1e-9,abs_tol=1e-8) for u,v in zip(a,b)):
                    raise AssertionError((name,i,a,b))
                maxima[i]=max(maxima[i],max((abs(u-v) for u,v in zip(a,b)),default=0))
        entry={'model':name,'parameters':n,'nodes':len(p.nodes),'shared_nodes':p.shared,'folded':p.folded,
               'evaluations':20,'max_abs_error':dict(zip(['value','jvp','gradient','hvp'],maxima)),
               'prepare_seconds':median_time(m.prepare),'python_seconds':median_time(lambda:p.run(x,[[1]],d)),
               'torch_seconds':median_time(lambda:torch_run(f,x,d))}
        report['models'].append(entry); print(json.dumps(entry),flush=True)
    p=prepare('AXIOMAD 2\ninputs 0 0 1\n'+'unary 0 neg\n'*300+'output 0',[])
    report['checkpoint_chain']={'full':p.run([],[[2]],input_direction=[[3]]).stats,
                                'block17':p.run([],[[2]],input_direction=[[3]],checkpoint=17).stats}
    args.output.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__': main()
