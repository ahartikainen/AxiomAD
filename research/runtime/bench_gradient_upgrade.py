"""Compare two AxiomAD release libraries and an actual Stan 2.40 gradient.

Compile fixtures/bench/regression.stan with BridgeStan (stanc --O1, C++ -O2).
Use a release baseline built before upgrading. No model-specific AxiomAD code.
All timed calls evaluate the same absolute target including the Jacobian.
"""
import argparse
import ctypes as C
import hashlib
import json
from pathlib import Path
import platform
import re
import statistics
import subprocess
import tempfile
import time

import numpy as np

from bench_stan_phases import BridgeNative, D, P
from native import PreparedNative
from stan_mir import lower_mir


MODEL = Path(__file__).parent / 'fixtures' / 'bench' / 'regression.stan'


def measure(calls, repeats):
    timings = {name: [] for name in calls}
    names = list(calls)
    for batch in range(repeats):
        for name in names[batch % len(names):] + names[:batch % len(names)]:
            start = time.perf_counter_ns()
            for call in calls[name]:
                if call():
                    raise RuntimeError(f'{name} failed during timing')
            timings[name].append((time.perf_counter_ns() - start) / len(calls[name]))
    return {name: statistics.median(values) for name, values in timings.items()}, timings


def axiomad_calls(model, points):
    p = model.parameter_count
    dst = (C.c_double * (p + 1))()
    error = C.create_string_buffer(1024)
    sources = [(C.c_double * (p + 1))(*x, 1.) for x in points]
    f = model._lib.axd_gradient
    calls = [lambda s=s: f(model._handle, s, p + 1, dst, p + 1, error, len(error)) for s in sources]
    return calls, lambda: np.array(dst)


def stan_calls(model, points):
    p = model.n
    dst = (C.c_double * p)()
    val, error = C.c_double(), P()
    sources = [(C.c_double * p)(*x) for x in points]
    f = model.lib.bs_log_density_gradient
    calls = [lambda s=s: f(model.model, False, True, s, C.byref(val), dst, C.byref(error)) for s in sources]
    return calls, lambda: np.array((val.value, *dst))


def compare(args, directory, mir, n):
    rng = np.random.default_rng(3701 + n)
    x = rng.normal(size=(n, 4))
    y = x @ np.array([.5, -.4, .2, .1]) + rng.normal(size=n)
    data = dict(N=n, K=4, X=x.tolist(), y=y.tolist())
    path = directory / f'regression-{n}.json'
    path.write_text(json.dumps(data))
    points = rng.uniform(-1, 1, (args.points, 5))
    points[0] = [0., -0., 0., -0., 0.]
    low = lower_mir(mir, data, target_mode='prepared-full')
    with (PreparedNative(low.text, low.data, library=args.baseline) as before,
          PreparedNative(low.text, low.data, library=args.candidate) as after,
          BridgeNative(args.stan_model, path, require_hessian=False) as stan):
        if f'--{args.stan_optimization}' not in stan.info.split('stancflags = ')[-1].split():
            raise ValueError('compiled Stan optimization level does not match request')
        if [re.sub(r'\[(\d+)\]', r'.\1', name) for name in low.param_names] != stan.names:
            raise ValueError('parameter order mismatch')
        a, read_a = axiomad_calls(before, points)
        b, read_b = axiomad_calls(after, points)
        c, read_c = stan_calls(stan, points)
        errors = np.zeros(2)
        for fa, fb, fc in zip(a, b, c, strict=True):
            if fa() or fb() or fc():
                raise RuntimeError('gradient validation failed')
            aa, bb, cc = read_a(), read_b(), read_c()
            # Stronger than a tolerance comparison for this schedule-only update.
            np.testing.assert_array_equal(aa.view(np.uint64), bb.view(np.uint64))
            np.testing.assert_allclose(bb, cc, rtol=1e-8, atol=1e-8, equal_nan=False)
            errors = np.maximum(errors, [abs(bb[0]-cc[0]), np.max(abs(bb[1:]-cc[1:]))])
        calls = dict(baseline=a, candidate=b, stan=c)
        median, timings = measure(calls, args.repeats)
        return dict(n=n, k=4, points=args.points, repeats=args.repeats,
                    median_ns=median, batch_ns=timings,
                    baseline_over_candidate=median['baseline']/median['candidate'],
                    stan_over_candidate=median['stan']/median['candidate'],
                    max_value_abs_error=float(errors[0]), max_gradient_abs_error=float(errors[1]),
                    baseline_candidate_bitwise_equal=True, stan_info=stan.info)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('baseline', 'candidate', 'stan-model', 'stanc', 'output'):
        parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--sizes', nargs='+', type=int, default=[100, 1000, 5000])
    parser.add_argument('--stan-optimization', choices=['O0', 'O1', 'Oexperimental'], default='O1')
    parser.add_argument('--points', type=int, default=128)
    parser.add_argument('--repeats', type=int, default=9)
    args = parser.parse_args()
    if args.points < 1 or args.repeats < 1 or any(n < 1 for n in args.sizes):
        parser.error('positive sizes, points and repeats required')
    version = subprocess.check_output([str(args.stanc), '--version'], text=True).strip()
    if '2.40.0' not in version:
        parser.error('stanc 2.40.0 required')
    sha256 = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    report = dict(platform=platform.platform(), stanc=version, mode='prepared-full',
                  stan_optimization=args.stan_optimization,
                  sha256={k: sha256(v) for k,v in dict(baseline=args.baseline, candidate=args.candidate,
                                                      stan_model=args.stan_model, stan_source=MODEL).items()},
                  timing='warm prepacked ABI, includes ctypes call, excludes preparation', results=[])
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        mir = subprocess.check_output([str(args.stanc), '--O0', '--debug-mir',
                                       '--o='+str(directory/'regression.hpp'), str(MODEL)], text=True)
        for n in args.sizes:
            row = compare(args, directory, mir, n)
            report['results'].append(row)
            print(json.dumps(row), flush=True)
            args.output.write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
