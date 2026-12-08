#!/usr/bin/env python3
"""Independent mpmath comparison of the native density trace (not a proof)."""
import argparse
import csv
import json
import math
from pathlib import Path

import mpmath as mp


def reference(row):
    # Decimal strings round-trip through Python float; mp receives exact
    # binary64 inputs, not an idealized decimal representation.
    a, b, d0, d1 = (mp.mpf(float(row[k])) for k in ('a', 'b', 'd0', 'd1'))
    family, coord = row['family'], row['coordinates']
    if family == 'jet':
        return {'value': mp.loggamma(a), 'g0': mp.digamma(a), 'aa': mp.polygamma(1, a)}
    u, v = a, b
    if coord != 'positive':
        a, b = mp.exp(u), mp.exp(v)
    y = [mp.mpf(float(x)) for x in row['observations'].split(';')]
    n = len(y)
    s = mp.fsum(mp.log(x) for x in y)
    if family == 'gamma':
        t = mp.fsum(y)
        z = n*(a*mp.log(b)-mp.loggamma(a))+(a-1)*s-b*t
        ga = n*(mp.log(b)-mp.digamma(a))+s
        gb = n*a/b-t
        aa, ab, bb = -n*mp.polygamma(1,a), n/b, -n*a/b**2
    elif family == 'beta':
        t = mp.fsum(mp.log1p(-x) for x in y)
        z = -n*(mp.loggamma(a)+mp.loggamma(b)-mp.loggamma(a+b))+(a-1)*s+(b-1)*t
        ga = n*(mp.digamma(a+b)-mp.digamma(a))+s
        gb = n*(mp.digamma(a+b)-mp.digamma(b))+t
        ab = n*mp.polygamma(1,a+b)
        aa, bb = ab-n*mp.polygamma(1,a), ab-n*mp.polygamma(1,b)
    else:
        raise ValueError(f'unknown family {family}')
    if coord != 'positive':
        aa, ab, bb = a*(a*aa+ga), a*b*ab, b*(b*bb+gb)
        ga, gb = a*ga, b*gb
        if coord == 'log_jacobian':
            z += u+v
            ga += 1
            gb += 1
    return dict(value=z, g0=ga, g1=gb, aa=aa, ab=ab, bb=bb, h0=aa*d0+ab*d1, h1=ab*d0+bb*d1)


def check(path, tolerance):
    if not math.isfinite(tolerance) or tolerance < 0:
        raise ValueError("tolerance must be finite and nonnegative")
    mp.mp.dps = 100
    counts = {}
    maxima = {}
    failures = []
    with path.open(newline='') as stream:
        for i, row in enumerate(csv.DictReader(stream), 2):
            family = row['family']
            counts[family] = counts.get(family, 0)+1
            for key, want in reference(row).items():
                got = mp.mpf(float(row[key]))
                error = abs(got-want)/(1+abs(want))
                label = f'{family}.{key}'
                if label not in maxima or error > maxima[label]['scaled_error']:
                    maxima[label] = {'scaled_error': float(error), 'line': i, 'coordinates': row['coordinates'], 'a': row['a'], 'b': row['b']}
                if not mp.isfinite(error) or error > tolerance:
                    failures.append({'line':i,'field':key,'got':row[key],'reference':str(want),'scaled_error':str(error)})
    expected = {'jet': 14, 'gamma': 2737, 'beta': 2737}
    if counts != expected:
        raise ValueError(f'wrong native fixture counts: {counts}, expected {expected}')
    return {'digits':mp.mp.dps,'metric':'abs(got-ref)/(1+abs(ref))','tolerance':tolerance,'counts':counts,'maxima':maxima,'failure_count':len(failures),'first_failures':failures[:20]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trace',type=Path)
    parser.add_argument('--tolerance',type=float,default=1e-8)
    args = parser.parse_args()
    result=check(args.trace,args.tolerance)
    print(json.dumps(result,indent=2))
    return int(result['failure_count']>0)


if __name__ == '__main__':
    raise SystemExit(main())
