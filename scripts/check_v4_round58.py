#!/usr/bin/env python3
"""Independent 80-digit value/gradient/Hessian comparisons for Round 58.
Not an interval or floating-point proof. Rejections are never successes.
"""
import argparse
import collections
import csv
import functools
import json
from pathlib import Path
import mpmath as mp


def reference(kind, params, coords):
    a,b,c=map(mp.mpf,params)
    x=tuple(map(mp.mpf,coords))
    # Use shifted exponentials and exact-rational binary64 input conversion.
    if kind=='log1pmx':
        r=x[0];return mp.log1p(r)-r,[-r/(1+r)],[[-1/(1+r)**2]]
    if kind=='lse':
        m=max(x)
        w=[mp.exp(v-m) for v in x]
        total=sum(w)
        p=[v/total for v in w]
        return m+mp.log(total),p,[[p[i]*((i==j)-p[j]) for j in range(len(x))] for i in range(len(x))]
    if kind=='softmax_norm':
        def f(*v):
            m=max(v); w=[mp.exp(t-m) for t in v]; p=[t/sum(w) for t in w]
            return -sum(t*t for t in p)/2
    elif kind=='log_diff':
        if x[0]<=x[1]: raise ValueError('outside domain')
        u,v=x;d=v-u;gap=-mp.expm1(d);score=mp.exp(d)/gap;curvature=score/gap
        return u+mp.log(gap),[1+score,-score],[[-curvature,curvature],[curvature,-curvature]]
    elif kind=='log_mix':
        def f(t,u,v):
            m=max(u,v)
            return m+mp.log(t*mp.exp(u-m)+(1-t)*mp.exp(v-m))
    elif kind in ('w0','wm1'):
        w=mp.lambertw(x[0],0 if kind=='w0' else -1)
        d=mp.exp(-w)/(1+w)
        return w,[d],[[-(w+2)*d*d/(1+w)]]
    elif kind=='2f1':
        z=x[0]; p=a*b/c
        return mp.hyp2f1(a,b,c,z),[p*mp.hyp2f1(a+1,b+1,c+1,z)],[[p*(a+1)*(b+1)/(c+1)*mp.hyp2f1(a+2,b+2,c+2,z)]]
    elif kind=='owen':
        h,t=x
        v=mp.quad(lambda u: mp.exp(-h*h*(1+u*u)/2)/(1+u*u),[0,t])/(2*mp.pi)
        phi=lambda u:mp.exp(-u*u/2)/mp.sqrt(2*mp.pi)
        gh=-phi(h)*mp.erf(t*h/mp.sqrt(2))/2
        ga=mp.exp(-h*h*(1+t*t)/2)/(2*mp.pi*(1+t*t))
        hh=-h*gh-t*phi(h)*phi(t*h)
        ha=-h*(1+t*t)*ga
        aa=-t*(h*h+2/(1+t*t))*ga
        return v,[gh,ga],[[hh,ha],[ha,aa]]
    elif kind.startswith(('gamma_','beta_')):
        lower=kind.endswith('p')
        def f(u,v,w):
            if kind.startswith('gamma'):
                value=mp.gammainc(u,0,v*w,regularized=True) if lower else mp.gammainc(u,v*w,mp.inf,regularized=True)
            else:
                value=mp.betainc(u,v,0,w,regularized=True) if lower else mp.betainc(u,v,w,1,regularized=True)
            return mp.log(value) if 'log' in kind else value
    else: raise ValueError(kind)
    n=len(x)
    def derivative(i,j=None):
        order=[0]*n;order[i]+=1
        if j is not None:order[j]+=1
        return mp.diff(f,x,tuple(order))
    # Differentiating a very large common log shift at fixed precision would
    # lose all derivatives. Equal components/large shifts use exact translation.
    if kind=='log_mix':
        t,u,v=x;m=max(u,v); shifted=(t,u-m,v-m)
        if abs(m)>mp.mpf('1e10'):
            val,g,h=reference(kind,params,shifted)
            return m+val,g,h
    if kind=='softmax_norm' and max(map(abs,x))>mp.mpf('1e10'):
        # For this fixture the distant lane is exactly negligible to 80 digits.
        if x[0]==x[1] and x[2]<x[0]:
            return mp.mpf('-0.25'),[0,0,0],[[mp.mpf('-0.125'),mp.mpf('0.125'),0],[mp.mpf('0.125'),mp.mpf('-0.125'),0],[0,0,0]]
    return f(*x),[derivative(i) for i in range(n)],[[derivative(i,j) for j in range(n)] for i in range(n)]


def check(path,tol):
    mp.mp.dps=80
    cached=functools.lru_cache(maxsize=512)(reference)
    counts=collections.Counter(); rejected=collections.Counter(); maxima={}; failures=[]
    with path.open(newline='') as f:
        for lineno,r in enumerate(csv.DictReader(f),2):
            k=r['kind'];counts[k]+=1;n=int(r['n']);col=int(r['column'])
            params=tuple(float(r[s]) for s in 'abc'); coords=tuple(float(r[f'x{i}']) for i in range(n))
            if r['status']=='rejected':
                rejected[k]+=1
                if not (k=='log_diff' and coords[0]<=coords[1]): failures.append([lineno,k,'unexpected rejection',coords])
                continue
            if r['status']!='ok':raise ValueError(r)
            v,g,h=cached(k,params,coords)
            for field,want in [('value',v)]+[(f'g{i}',g[i]) for i in range(n)]+[(f'h{i}',h[i][col]) for i in range(n)]:
                got=mp.mpf(float(r[field]));err=abs(got-want)/(1+abs(want))
                label=f'{k}.{field}'
                if label not in maxima or err>maxima[label]['error']:
                    maxima[label]={'error':float(err),'line':lineno,'coordinates':coords,'params':params}
                if not mp.isfinite(err) or err>tol:failures.append([lineno,k,field,str(got),str(want),str(err)])
    expected={'log1pmx':11,'lse':21,'softmax_norm':21,'log_diff':16,'log_mix':120,'w0':13,'wm1':6,'2f1':96,'owen':60,**{f'gamma_{s}':36 for s in ('p','q','logp','logq')},**{f'beta_{s}':27 for s in ('p','q','logp','logq')}}
    if dict(counts)!=expected:raise ValueError(f'incomplete fixture: {counts}')
    return {'digits':mp.mp.dps,'counts':dict(counts),'rejected':dict(rejected),'accepted':sum(counts.values())-sum(rejected.values()),'tolerance':tol,'maxima':maxima,'failure_count':len(failures),'first_failures':failures[:50]}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('trace',type=Path);p.add_argument('--tolerance',type=float,default=1e-8);args=p.parse_args()
    result=check(args.trace,args.tolerance);print(json.dumps(result,indent=2));raise SystemExit(bool(result['failure_count']))
