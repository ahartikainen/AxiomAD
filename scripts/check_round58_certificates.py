#!/usr/bin/env python3
"""Offline exact-rational admission experiment for native Round 58 reports.

This Python implementation mirrors the Lean-proved formulas in
Round58HypergeometricAdmission, Round58NativeCertificates,
SpecialFunctionCertificate and BinaryRangeReduction. Python/Lean code
correspondence and CSV provenance are not formally verified. No libm or
mpmath is used in acceptance arithmetic. Optional generated Lean fixtures
can independently rerun the same decisions with audited compiled modules.
"""
import argparse
import csv
from fractions import Fraction as Q
import json
import math
from pathlib import Path


def rational(text):
    value=float(text)
    if not math.isfinite(value):
        raise ValueError('nonfinite native report')
    return Q(value)


def literal(value):
    value=Q(value)
    return f'({value.numerator} / {value.denominator} : ℚ)'


def accept_ball(mid,radius,reported,tol):
    return 0<=radius and abs(reported-mid)+radius<=tol


def hyper_ball(a,b,c,z,n):
    # Exactly the certifiedFast recurrence, including the first omitted term.
    if c<=0 or n<=0:return None
    ratio=(1+abs(a)/n)*(1+abs(b)/n)*abs(z)
    if ratio>=1:return None
    p,t=Q(0),Q(1)
    for k in range(n):
        p+=t
        t*= (a+k)*(b+k)*z/((c+k)*(k+1))
    return p,abs(t)/(1-ratio)


def accept_2f1(a,b,c,z,n,reported,tols):
    if abs(z)>=1 or c<=0:return False
    p=a*b/c
    for k,(scale,value,tol) in enumerate(zip((Q(1),p,p*(a+1)*(b+1)/(c+1)),reported,tols)):
        ball=hyper_ball(a+k,b+k,c+k,z,n)
        if ball is None or not accept_ball(scale*ball[0],abs(scale)*ball[1],value,tol):return False
    return True


def log_ball(x,n):
    if x<=0:raise ValueError('positive log argument required')
    t=(x-1)/(x+1); t2=t*t; power=t; p=Q(0)
    for k in range(n):
        p+=power/(2*k+1)
        power*=t2
    return 2*p,2*abs(power)/(1-t2)


def exp_ball_unit(x,n):
    if abs(x)>1 or n<=0:return None
    p,t=Q(0),Q(1)
    for k in range(n):
        p+=t; t*=x/(k+1)
    radius=abs(t)*Q(n+1,n)
    return p-radius,p+radius


def exp_bounds(x,n):
    # BinaryRangeReduction.expAutoPrec: exact rational nearest index, then
    # interval reduction and endpoint Taylor error. Bound resource usage.
    if abs(x)>1024 or not 8<=n<=256:return None
    log2,r=log_ball(Q(2),n)
    k=(x/log2+Q(1,2))//1
    center=x-k*log2; radius=abs(k)*r
    lo=exp_ball_unit(center-radius,n); hi=exp_ball_unit(center+radius,n)
    if lo is None or hi is None:return None
    scale=Q(2)**k
    return max(Q(0),scale*lo[0]),scale*hi[1]


def forward_bounds(w,n):
    bounds=exp_bounds(w,n)
    if bounds is None:return None
    lo,hi=bounds
    return (w*hi,w*lo) if w<0 else (w*lo,w*hi)


def accept_lambert_bracket(lower,p,l,u,n):
    if l>u or (u>-1 if lower else l< -1):return False
    a,b=forward_bounds(l,n),forward_bounds(u,n)
    if a is None or b is None:return False
    return b[1]<=p<=a[0] if lower else a[1]<=p<=b[0]


def accept_log1pmx(r,reported,tol,n):
    if r<=-1:return False
    mid,rad=log_ball(1+r,n)
    return accept_ball(mid-r,rad,reported,tol)


def check(trace,output):
    commands={'Round58HypergeometricAdmission':[],'Round58NativeCertificates':[]}
    hyper=commands['Round58HypergeometricAdmission']; other=commands['Round58NativeCertificates']
    counts={'2f1':0,'lambert':0,'log1pmx':0}; seen=set(); failures=[]; brackets=[]
    for row in csv.DictReader(trace.open(newline='')):
        kind=row['kind']
        if kind not in ('2f1','w0','wm1','log1pmx'):continue
        key=tuple(row[k] for k in ('kind','a','b','c','x0','column'))
        if key in seen or row['status']!='ok' or row['column']!='0' or row['n']!='1':
            raise ValueError(f'invalid or duplicate certificate record: {key}')
        seen.add(key)
        x=rational(row['x0']); v,d,h=(rational(row[k]) for k in ('value','g0','h0'))
        if kind=='2f1':
            a,b,c=(rational(row[k]) for k in 'abc'); n=192 if abs(x)>Q(1,2) else 96
            tol=[Q(1,10**8)*(1+abs(t)) for t in (v,d,h)]
            ok=accept_2f1(a,b,c,x,n,(v,d,h),tol)
            cmd=f'accept2F1 {literal(a)} {literal(b)} {literal(c)} {literal(x)} {n} '+' '.join(map(literal,(v,d,h,*tol)))
            hyper.append((cmd,True)); counts['2f1']+=1
        elif kind=='log1pmx':
            tol=Q(1,10**12)*(abs(v)+Q(1,10**32));ok=accept_log1pmx(x,v,tol,48)
            other.append((f'acceptLog1pmx {literal(x)} {literal(v)} {literal(tol)} 48',True));counts['log1pmx']+=1
        else:
            # Native location is untrusted. A small residual alone is not
            # an enclosure; independently bound both endpoint images.
            width=Q(1,10**9)*max(abs(v),Q(1,10**300)) if v else Q(1,10**12)
            lo,hi=v-width,v+width;lower=kind=='wm1'
            ok=accept_lambert_bracket(lower,x,lo,hi,32)
            other.append((f'acceptLambertBracket {str(lower).lower()} {literal(x)} {literal(lo)} {literal(hi)} 32',True));counts['lambert']+=1
            brackets.append({'branch':kind,'input':str(x),'lower':str(lo),'upper':str(hi),'admitted':ok})
        if not ok:failures.append(key)
    if counts!={'2f1':96,'lambert':19,'log1pmx':11}:raise ValueError(f'incomplete certificate trace: {counts}')
    controls=[
        ('2f1 wrong derivative',accept_2f1(Q(1),Q(1),Q(1),Q(0),16,(Q(1),Q(99),Q(2)),(Q(0),)*3)),
        ('log1pmx wrong value',accept_log1pmx(Q(0),Q(1),Q(0),16)),
        ('Lambert wrong interval',accept_lambert_bracket(False,Q(1),Q(2),Q(3),32)),
        ('Lambert wrong branch',accept_lambert_bracket(True,Q(-1,10),Q(0),Q(1),32)),
    ]
    hyper.append(('accept2F1 1 1 1 0 16 1 99 2 0 0 0',False))
    other.extend([('acceptLog1pmx 0 1 0 16',False),('acceptLambertBracket false 1 2 3 32',False),('acceptLambertBracket true (-1/10) 0 1 32',False)])
    output.mkdir(parents=True,exist_ok=True)
    for module,cmds in commands.items():
        source=f'import {module}\nopen AxiomADResearch.{module}\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0\n'
        source+='\n'.join(f'#eval {cmd}' for cmd,_ in cmds)+'\n'
        (output/f'{module}Fixture.lean').write_text(source)
        (output/f'{module}Expected.json').write_text(json.dumps([ok for _,ok in cmds])+'\n')
    report={'arithmetic':'Python Fraction, exact rational formulas mirrored from audited Lean theorems','counts':counts,'admitted':sum(counts.values())-len(failures),'failures':failures,'negative_controls':dict(controls),'lambert_brackets':brackets,'scope':'2F1 value/argument jets, log1pmx values and Lambert root locations. Python/Lean and native/CSV correspondence are not formally verified. Generated Lean fixtures not run by this script.'}
    (output/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    return report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('trace',type=Path);p.add_argument('--output',type=Path,required=True);args=p.parse_args()
    r=check(args.trace,args.output);print(json.dumps({k:v for k,v in r.items() if k!='lambert_brackets'},indent=2));raise SystemExit(bool(r['failures'] or any(r['negative_controls'].values())))
