"""Serial NumPy diagnostic, not native AxiomAD or Stan timing.

Run with OPENBLAS_NUM_THREADS=1, MKL_NUM_THREADS=1 and OMP_NUM_THREADS=1
set BEFORE Python starts. Validates all measured points before timing.
"""
import argparse
import csv
import platform
import statistics
import sys
import time
import numpy as np

from execution_cost import ExecutionCost, first_profitable_evaluation
from qr_experiment import AugmentedQR, direct


def measure(f, points, repeats):
    for b,s in points:
        f(b,s)
    t=[]
    for _ in range(repeats):
        start=time.perf_counter_ns()
        for b,s in points:
            f(b,s)
        t.append((time.perf_counter_ns()-start)/len(points))
    return statistics.median(t)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repeats',type=int,default=15)
    args=p.parse_args()
    if args.repeats<1:
        p.error('repeats must be positive')
    print(f'# {platform.platform()} NumPy {np.__version__}; synthetic data; likelihood only',file=sys.stderr)
    w=csv.writer(sys.stdout)
    w.writerow(['n','p','qr_setup_us','direct_us','qr_us','ratio','break_even_evals','max_gradient_abs_error'])
    rng=np.random.default_rng(15003)
    for n,p in ((100,4),(1000,4),(5000,4),(20000,4),(100000,4),(5000,32),(20000,32),(100000,32)):
        x=rng.normal(size=(n,p)); y=rng.normal(size=n)
        times=[]
        for _ in range(5):
            t=time.perf_counter_ns(); qr=AugmentedQR(x,y); times.append(time.perf_counter_ns()-t)
        prep=statistics.median(times)
        points=[(rng.normal(size=p),rng.uniform(-1,1)) for _ in range(30)]
        err=0.
        for b,s in points:
            a,g=direct(x,y,b,s); aa,gg=qr.value_gradient(b,s)
            np.testing.assert_allclose(aa,a,rtol=1e-10,atol=1e-9)
            np.testing.assert_allclose(gg,g,rtol=1e-10,atol=1e-8)
            err=max(err,float(np.max(np.abs(g-gg))))
        a=measure(lambda b,s:direct(x,y,b,s),points,args.repeats)
        b=measure(qr.value_gradient,points,args.repeats)
        cross=first_profitable_evaluation(ExecutionCost('direct',0,a),ExecutionCost('qr',prep,b))
        w.writerow([n,p,prep/1000,a/1000,b/1000,a/b,cross,err])


if __name__=='__main__':
    main()
