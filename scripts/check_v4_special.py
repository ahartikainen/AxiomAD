#!/usr/bin/env python3
"""Independent mpmath/SciPy check, not a floating-point proof.

CDF values and local derivative formulae use 80-digit mpmath. Inverse
locations use SciPy's inverse routines, with derivatives at that location.
Rejected calls are reported separately, never counted as successes.
"""
import argparse
import collections
import csv
import functools
import json
import math
from pathlib import Path

import mpmath as mp
from scipy import special


@functools.lru_cache(maxsize=4096)
def tails(family, a, b, x):
    a, b, x = map(mp.mpf, (a, b, x))
    if family == "gamma":
        if x < a + 1:
            p = mp.gammainc(a, 0, x, regularized=True)
            q = 1 - p
        else:
            q = mp.gammainc(a, x, mp.inf, regularized=True)
            p = 1 - q
        pdf = mp.exp((a-1)*mp.log(x)-x-mp.loggamma(a))
        score = (a-1)/x-1
    else:
        if a == b and x == mp.mpf('0.5'):
            p = q = mp.mpf('0.5')  # exact reflection identity
        elif x <= (a+1)/(a+b+2):
            p = mp.betainc(a, b, 0, x, regularized=True)
            q = 1-p
        else:
            q = mp.betainc(b, a, 0, 1-x, regularized=True)
            p = 1-q
        pdf = mp.exp((a-1)*mp.log(x)+(b-1)*mp.log1p(-x)-mp.loggamma(a)-mp.loggamma(b)+mp.loggamma(a+b))
        score = (a-1)/x-(b-1)/(1-x)
    return p, q, pdf, score


@functools.lru_cache(maxsize=512)
def point(family,a,b,x):
    a,b,x=map(mp.mpf,(a,b,x))
    if family == 'gamma':
        v = a*mp.log(b)-mp.loggamma(a)+(a-1)*mp.log(x)-b*x
        g = [mp.log(b)-mp.digamma(a)+mp.log(x),a/b-x,(a-1)/x-b]
        h = [-mp.polygamma(1,a),1/b,1/x,-a/b**2,-1,-(a-1)/x**2]
    else:
        v = -mp.loggamma(a)-mp.loggamma(b)+mp.loggamma(a+b)+(a-1)*mp.log(x)+(b-1)*mp.log1p(-x)
        g = [mp.digamma(a+b)-mp.digamma(a)+mp.log(x),mp.digamma(a+b)-mp.digamma(b)+mp.log1p(-x),(a-1)/x-(b-1)/(1-x)]
        t = mp.polygamma(1,a+b)
        h = [t-mp.polygamma(1,a),t,1/x,t-mp.polygamma(1,b),-1/(1-x),-(a-1)/x**2-(b-1)/(1-x)**2]
    return v,g,h


def inverse(family,a,b,p):
    return float(special.gammaincinv(a,p) if family=='gamma' else special.betaincinv(a,b,p))


def reference(kind,a,b,x):
    if kind in ('normal_quantile','inverse_erfc'):
        v = float(special.ndtri(x) if kind=='normal_quantile' else special.erfcinv(x))
        z=mp.mpf(v)
        if kind=='normal_quantile':
            d=mp.sqrt(2*mp.pi)*mp.exp(z*z/2)
            return z,d,z*d*d
        d=-mp.sqrt(mp.pi)*mp.exp(z*z)/2
        return z,d,2*z*d*d
    if kind.startswith('normal_'):
        z=mp.mpf(x); lower=kind.endswith('p')
        v=mp.erfc((-z if lower else z)/mp.sqrt(2))/2
        d=mp.exp(-z*z/2)/mp.sqrt(2*mp.pi)*(1 if lower else -1)
        if 'log' in kind:
            return mp.log(v),d/v,(d/v)*(-z-d/v)
        return v,d,-z*d
    if kind in ('erf','erfc'):
        z=mp.mpf(x); d=2*mp.exp(-z*z)/mp.sqrt(mp.pi)
        if kind=='erfc': return mp.erfc(z),-d,2*z*d
        return mp.erf(z),d,-2*z*d
    if kind.endswith('_quantile'):
        family=kind.split('_')[0]
        v=inverse(family,a,b,x)
        if not (v>0 and math.isfinite(v)) or (family=='beta' and v>=1):
            raise ValueError('independent inverse reached endpoint')
        aa,bb,z=map(mp.mpf,(a,b,v))
        if family=='gamma':
            pdf=mp.exp((aa-1)*mp.log(z)-z-mp.loggamma(aa))
            score=(aa-1)/z-1
        else:
            pdf=mp.exp((aa-1)*mp.log(z)+(bb-1)*mp.log1p(-z)-mp.loggamma(aa)-mp.loggamma(bb)+mp.loggamma(aa+bb))
            score=(aa-1)/z-(bb-1)/(1-z)
        return mp.mpf(v),1/pdf,-score/pdf**2
    if '_point_' in kind:
        family,_,index=kind.split('_')
        v,g,h=point(family,a,b,x)
        if index=='mixed':
            return h[1],h[2],h[4]
        i=int(index)
        return v,g[i],h[[0,3,5][i]]
    if kind.startswith(('gamma_','beta_')):
        family,quantity=kind.split('_')
        p,q,pdf,score=tails(family,a,b,x)
        lower=quantity.endswith('p')
        v=p if lower else q
        d=pdf if lower else -pdf
        if quantity.startswith('log'):
            return mp.log(v),d/v,(d/v)*(score-d/v)
        return v,d,d*score
    x=mp.mpf(x)
    if kind=='gamma':
        g=mp.gamma(x); d=mp.digamma(x)
        return g,g*d,g*(d*d+mp.polygamma(1,x))
    if kind=='lgamma':
        return mp.loggamma(x),mp.digamma(x),mp.polygamma(1,x)
    if kind=='polygamma':
        return tuple(mp.polygamma(int(a)+i,x) for i in range(3))
    if kind.startswith('bessel_'):
        fn={'bessel_j':mp.besselj,'bessel_i':mp.besseli,'bessel_k':mp.besselk}[kind]
        n=mp.mpf(a)
        v=fn(n,x)
        if kind=='bessel_j':
            return v,(fn(n-1,x)-fn(n+1,x))/2,(fn(n-2,x)-2*v+fn(n+2,x))/4
        d=(fn(n-1,x)+fn(n+1,x))/2
        return v,-d if kind=='bessel_k' else d,(fn(n-2,x)+2*v+fn(n+2,x))/4
    raise ValueError(f'unknown kind {kind}')


def check(path,tolerance):
    if not math.isfinite(tolerance) or tolerance<0:
        raise ValueError('invalid tolerance')
    mp.mp.dps=80
    counts=collections.Counter(); rejected=collections.Counter(); maxima={}; failures=[]
    rejection_reasons=collections.Counter()
    with path.open(newline='') as stream:
        for i,row in enumerate(csv.DictReader(stream),2):
            kind=row['kind']; counts[kind]+=1
            a,b,x=(float(row[k]) for k in ('a','b','x'))
            if row['status']=='rejected':
                rejected[kind]+=1
                if kind in ('normal_quantile','inverse_erfc'):
                    reason='inverse derivative overflow or endpoint'
                elif kind.endswith('_quantile'):
                    v=inverse(kind.split('_')[0],a,b,x)
                    reason='independent endpoint' if v in (0.,1.) and kind.startswith('beta') else 'finite-location rejection'
                else:
                    reason='gamma overflow' if kind=='gamma' and x>171 else 'other'
                rejection_reasons[reason]+=1
                if kind not in ('beta_quantile','gamma_quantile','normal_quantile','inverse_erfc','gamma'):
                    failures.append({'line':i,'kind':kind,'reason':'unexpected rejection'})
                continue
            if row['status']!='ok':
                raise ValueError('invalid trace status')
            try:
                want=reference(kind,a,b,x)
                for field,v in zip(('value','first','second'),want):
                    got=mp.mpf(float(row[field]))
                    err=abs(got-v)/(1+abs(v))
                    label=f'{kind}.{field}'
                    if not mp.isfinite(err) or err>tolerance:
                        failures.append({'line':i,'kind':kind,'field':field,'a':a,'b':b,'x':x,'got':row[field],'reference':str(v),'error':str(err)})
                    if label not in maxima or err>maxima[label]['scaled_error']:
                        maxima[label]={'scaled_error':float(err),'line':i,'a':a,'b':b,'x':x}
            except Exception as exc:
                failures.append({'line':i,'kind':kind,'a':a,'b':b,'x':x,'reference_error':str(exc)})
    expected={f'{family}_{suffix}':size for family,size in [('gamma',110),('beta',900)] for suffix in ('p','q','logp','logq')}
    expected.update(normal_quantile=11,inverse_erfc=23,erf=11,erfc=11,normal_p=15,normal_q=15,normal_logp=15,normal_logq=15, gamma_quantile=90,beta_quantile=900,gamma=13,lgamma=13,polygamma=65,bessel_j=63,bessel_i=63,bessel_k=35)
    expected.update({f'{family}_point_{suffix}':108 for family in ('gamma','beta') for suffix in ('0','1','2','mixed')})
    if dict(counts)!=expected:
        raise ValueError(f'incomplete fixture: {counts}, expected {expected}')
    return {'digits':mp.mp.dps,'inverse_reference':'SciPy location, mpmath local derivatives','metric':'abs(got-ref)/(1+abs(ref))','tolerance':tolerance,'counts':dict(counts),'rejected':dict(rejected),'rejection_reasons':dict(rejection_reasons),'successful_rows':sum(counts.values())-sum(rejected.values()),'maxima':maxima,'failure_count':len(failures),'first_failures':failures[:50]}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('trace',type=Path); p.add_argument('--tolerance',type=float,default=1e-8)
    args=p.parse_args(); result=check(args.trace,args.tolerance)
    print(json.dumps(result,indent=2)); return int(result['failure_count']>0)


if __name__=='__main__':
    raise SystemExit(main())
