#!/usr/bin/env python3
"""Exercise the actual Rust certified API against the pinned Lean verifier.

Use AXIOMAD_LEAN, AXIOMAD_CERT_ADAPTER and LEAN_PATH from an audited build.
The independent rational oracle checks all returned words and radii.
"""
import argparse
import json
import os
import subprocess
import sys
import socketserver
import threading
from contextlib import contextmanager, nullcontext
import tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path

from check_native_shaped_budget import group, request, encode, independent_targets
from check_native_graph_budget import floating, word

@contextmanager
def batch_relay():
    """Test-only Unix socket relay to amortize Lean's import cost.

    This is not a production verifier and does not change the default direct
    process test. Forward each exact request line and its Lean response.
    """
    with tempfile.TemporaryDirectory() as tmp:
        address = str(Path(tmp)/'relay.sock')
        lean = subprocess.Popen([os.environ['AXIOMAD_LEAN'], '-j1', '-DwarningAsError=true',
                                 '--run', os.environ['AXIOMAD_CERT_ADAPTER'], '--batch-test'],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        class Handler(socketserver.StreamRequestHandler):
            def handle(self):
                request = self.rfile.read(8193)
                if not request.endswith(b'\n') or len(request) > 8192:
                    return
                lean.stdin.write(request)
                lean.stdin.flush()
                response = lean.stdout.readline(1024*1024+1)
                if response.startswith(b'AXIOMAD-CERT-1 ') and len(response) <= 1024*1024:
                    self.wfile.write(response)
        with socketserver.UnixStreamServer(address, Handler) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            wrapper = Path(tmp)/'lean-test-relay'
            wrapper.write_text(f'#!{sys.executable}\n' + f'''
import socket, sys
with socket.socket(socket.AF_UNIX) as s:
    s.connect({address!r})
    s.sendall(sys.stdin.buffer.read(8193))
    s.shutdown(socket.SHUT_WR)
    with s.makefile('rb') as f:
        response = f.read(1024*1024+1)
if not response.startswith(b'AXIOMAD-CERT-1 '):
    raise SystemExit(3)
sys.stdout.buffer.write(response)
''')
            wrapper.chmod(0o700)
            try:
                yield dict(os.environ, AXIOMAD_LEAN=str(wrapper), AXIOMAD_CERT_TIMEOUT_MS='120000')
            finally:
                lean.stdin.close()
                try:
                    lean.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    lean.kill(); lean.wait()
                lean.stdout.close()
                server.shutdown()
                thread.join()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('probe', type=Path)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--batch-relay', action='store_true', help='Test only: share one Lean import over a local Unix socket')
    p.add_argument('--case-filter', default='', help='Run matching labels only; full suite by default')
    args = p.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    probe = str(args.probe.resolve())
    a, b = group([4.], [0.5]), group([2.], [-1.])
    v = group([4., 2.], [0.5, -1.], vector=True)
    w = group([3., 1.], vector=True)
    # All public arithmetic tags, both policies, vectors and literal lanes.
    valid = [request([a], [[op, 0, 0]]) for op in (6, 7, 8, 10)]
    valid += [request([a,b], [[op, 0, 1]]) for op in (1,2,3,4)]
    valid += [request([v], [[9,0,0]]),
              request([group([4.,2.,-1.],[.5,-1.,2.],vector=True)], [[11,0,0]])]
    valid += [request([v,w], [[op,0,1],[5,2,0]]) for op in (1,2,3)]
    valid += [request([a,v], [[4,0,1],[5,2,0]]),
              request([v], [[3,0,0],[5,1,0]]),
              request([v], [[0,0,0],[3,0,1],[5,2,0]], literals=[w]),
              request([group([2.],[1.],vector=True)], [[5,0,0]]),
              request([a,b], [], output=1),
              request([group([4.])], [[7,0,0]]),
              request([a], [[0,0,0]], literals=[group([-0.])])]
    cases = [(f'valid-{i}-reuse-{reuse}', r, reuse, 0, True)
             for i,r in enumerate(valid) for reuse in (0,1)]
    cases += [('gradient',valid[14],1,1,True),('reject-then-recover',valid[0],1,2,True)]
    bad = [('zero-denominator', {**valid[0], 'toleranceDen':0}),
           ('too-tight',{**valid[0], 'toleranceNum':0}),
           ('singular-sqrt',request([group([0.],[1.])],[[10,0,0]])),
           ('singular-reciprocal',request([group([0.],[1.])],[[8,0,0]])),
           ('nonfinite-input',request([group([float('inf')],[1.])],[[6,0,0]])),
           ('nonfinite-direction',request([group([4.],[float('nan')])],[[6,0,0]])),
           ('unsupported-tag',request([a],[[12,0,0]])),
           ('invalid-shape',request([a,v],[[1,0,1]])),
           ('too-many-ops',request([a],[[6,i,0] for i in range(13)])),
           ('too-many-coordinates',request([group([1.]*25,[1.]*25,vector=True)],[[5,0,0]]))]
    cases += [(name,r,1,0,False) for name,r in bad]
    def run(case,env=None):
        label,r,reuse,mode,accept = case
        line = f'{mode} {r["toleranceNum"]} {r["toleranceDen"]} {encode(r,reuse)}\n'
        result = subprocess.run([probe],input=line,text=True,capture_output=True,env=env,timeout=180,check=True)
        fields = result.stdout.split()
        if not accept:
            if fields != ['0']: raise ValueError(f'{label}: unexpected result {fields}')
            return {'label':label,'accepted':False,'request':line.strip(),'output':result.stdout.strip(),'bounds':0}
        if not fields or fields[0] != '1': raise ValueError(f'{label}: rejected {result.stdout} {result.stderr}')
        n = int(fields[1]); words = [int(x) for x in fields[2:2+n]]
        radius = [Q(int(x),int(y)) for x,y in zip(fields[2+n::2],fields[3+n::2])]
        exact = independent_targets(r)
        if mode == 1: exact = exact[:(len(exact)+1)//2]
        if len(fields)!=2+3*n or len(exact)!=n or len(radius)!=n: raise ValueError(f'{label}: wrong coordinate count')
        for t,w,e in zip(exact,words,radius):
            if not abs(Q.from_float(floating(w))-t)<=e<=Q(r['toleranceNum'],r['toleranceDen']):
                raise ValueError(f'{label}: invalid radius {e}')
        return {'label':label,'accepted':True,'request':line.strip(),'output':result.stdout.strip(),'bounds':n}
    cases = [c for c in cases if args.case_filter in c[0]]
    with (batch_relay() if args.batch_relay else nullcontext(None)) as env, ThreadPoolExecutor(max_workers=args.workers) as pool:
        results = []
        for result in pool.map(lambda case: run(case,env),cases):
            results.append(result)
            (out/'results-partial.json').write_text(json.dumps(results,indent=2)+'\n')
            print(f"[passed] {result['label']}", flush=True)
    # Failure injection is not a test of malicious same-echo forgery: the
    # verifier installation and transport are explicitly trusted premises.
    with tempfile.TemporaryDirectory() as tmp:
        for name, body in [('nonzero-exit','raise SystemExit(4)'),
                           ('malformed-receipt','print("not a certificate")'),
                           ('timeout','import time; time.sleep(5)')]:
            if args.case_filter and args.case_filter not in name: continue
            fake = Path(tmp)/name
            fake.write_text(f'#!{sys.executable}\n{body}\n'); fake.chmod(0o700)
            env = dict(os.environ, AXIOMAD_LEAN=str(fake), AXIOMAD_CERT_TIMEOUT_MS='200')
            results.append(run((name,valid[0],1,0,False),env))
    if not results: raise ValueError('no matching fixtures')
    summary = {'transport':'test-only batch relay' if args.batch_relay else 'direct verifier process', 'fixtures':len(results), 'accepted':sum(r['accepted'] for r in results),
               'rejected':sum(not r['accepted'] for r in results),
               'independent_exact_bounds':sum(r['bounds'] for r in results)}
    (out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary))

if __name__ == '__main__':
    main()
