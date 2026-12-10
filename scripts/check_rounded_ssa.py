#!/usr/bin/env python3
"""Independent high-precision forward-AD oracle for experimental rounded SSA.

Decode the inputs exactly from their binary64 words; compute all input
partials and directional partials by forward differentiation, never using
native reverse accumulation or native interval/rounding kernels. Decimal
square roots and divisions are approximate, so these checks are numerical
regression evidence, not formal interval certification.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from decimal import Decimal as D, localcontext
import json
from pathlib import Path
import random
import struct
import subprocess


def word(x: float) -> str:
    return struct.pack('>d', x).hex()


def decode(x: str) -> D:
    return D.from_float(struct.unpack('>d', bytes.fromhex(x))[0])


@dataclass
class Jet:
    value: D
    tangent: D
    gradient: list[D]
    hvp: list[D]

    def unary(self, value, first, second):
        return Jet(value, first * self.tangent,
                   [first * a for a in self.gradient],
                   [first * b + second * self.tangent * a
                    for a, b in zip(self.gradient, self.hvp)])

    def add(self, b):
        return Jet(self.value + b.value, self.tangent + b.tangent,
                   [x + y for x, y in zip(self.gradient, b.gradient)],
                   [x + y for x, y in zip(self.hvp, b.hvp)])

    def neg(self):
        return self.unary(-self.value, D(-1), D(0))

    def mul(self, b):
        return Jet(self.value * b.value, self.tangent * b.value + self.value * b.tangent,
                   [x * b.value + self.value * y for x, y in zip(self.gradient, b.gradient)],
                   [h * b.value + x * b.tangent + self.tangent * y + self.value * k
                    for h, x, y, k in zip(self.hvp, self.gradient, b.gradient, b.hvp)])

    def inv(self):
        return self.unary(1 / self.value, -1 / self.value**2, 2 / self.value**3)

    def sqrt(self):
        v = self.value.sqrt()
        return self.unary(v, 1 / (2 * v), -1 / (4 * self.value * v))


def reference(words, code):
    n = len(words)
    t = [Jet(decode(v), decode(d), [D(i == j) for j in range(n)], [D(0)] * n)
         for i, (v, d) in enumerate(words)]
    for op, l, r, k in code:
        a = t[l]
        if op == 'add':
            z = a.add(t[r])
        elif op == 'sub':
            z = a.add(t[r].neg())
        elif op == 'mul':
            z = a.mul(t[r])
        elif op == 'neg':
            z = a.neg()
        elif op == 'square':
            z = a.mul(a)
        elif op == 'reciprocal':
            z = a.inv()
        elif op == 'div':
            z = a.mul(t[r].inv())
        elif op == 'fma':
            z = a.mul(t[r]).add(t[k])
        elif op == 'sqrt':
            z = a.sqrt()
        else:
            raise ValueError(op)
        t.append(z)
    return ([(j.value, j.tangent) for j in t],
            list(zip(t[-1].gradient, t[-1].hvp)))


def cases(count):
    rng = random.Random(138140)
    for i in range(count):
        # Includes non-dyadic division/root and repeated operands.
        vals = [rng.uniform(-4, 4), rng.uniform(0.5, 4), rng.uniform(0.5, 4), rng.uniform(-2, 2)]
        directions = [rng.uniform(-2, 2) for _ in vals]
        inp = [(word(v), word(d)) for v, d in zip(vals, directions)]
        c = [('neg', 0, 0, 0), ('square', 4, 0, 0), ('reciprocal', 1, 0, 0),
             ('sqrt', 2, 0, 0), ('div', 5, 1, 0), ('fma', 8, 7, 6),
             ('mul', 9, 3, 0), ('sub', 10, 4, 0), ('add', 11, 6, 0),
             ('fma', 12, 12, 12)]
        # Vary shared graph topology with extra polynomial nodes.
        for _ in range(i % 5):
            n = len(inp) + len(c)
            c.append((rng.choice(['add', 'sub', 'mul', 'fma']), n - 1,
                      rng.randrange(n), rng.randrange(n)))
        yield inp, c


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('probe', type=Path)
    p.add_argument('--cases', type=int, default=128)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    if args.cases < 1:
        p.error('cases must be positive')
    data = list(cases(args.cases))
    requests = [' '.join([str(len(w)), str(len(c)), *(x for pair in w for x in pair),
                          *(str(x) for node in c for x in node)]) for w, c in data]
    run = subprocess.run([str(args.probe.resolve())], input='\n'.join(requests) + '\n',
                         text=True, capture_output=True, check=True, timeout=600)
    lines = run.stdout.splitlines()
    assert len(lines) == len(data), 'unexpected number of probe responses'
    checks = 0
    max_width = D(0)
    with localcontext() as ctx:
        ctx.prec = 200
        for i, ((words, code), line) in enumerate(zip(data, lines)):
            parts = line.split()
            assert parts[0] == 'OK', f'well-conditioned graph {i} unexpectedly rejected'
            n = len(words) + len(code)
            assert len(parts) == 1 + 12 * n
            out = [tuple(decode(x) for x in parts[j:j + 3])
                   for j in range(1, len(parts), 3)]
            for estimate, lo, hi in out:
                assert lo <= estimate <= hi, (i, estimate, lo, hi)
            trace, adj = reference(words, code)
            # Independent references for all forward nodes and all initial
            # input gradient/HVP coordinates. Intermediate reverse entries
            # are checked for finite ordered bounds, not classical input partials.
            expected = [x for pair in trace + adj for x in pair]
            for value, (estimate, lo, hi) in zip(expected, out):
                assert lo <= value <= hi, (i, value, estimate, lo, hi)
                max_width = max(max_width, hi - lo)
                checks += 1
    report = {'status': 'passed', 'cases': len(data), 'reference_coordinates': checks,
              'precision_decimal_digits': 200, 'maximum_interval_width': str(max_width),
              'scope': 'Independent numerical regression, not a proof of native bounds'}
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
