#!/usr/bin/env python3
"""Independent rational oracle for the candidate-free exact arithmetic API.

This is a test of the actual Rust executable, not a proof of admission.
The expected arithmetic never uses machine floating point; float conversion
is only used to count representability of exact Fraction results.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import random
import struct
import subprocess

MASK = (1 << 52) - 1


def decode(w):
    exp = (w >> 52) & 2047
    if exp == 2047:
        return None
    mantissa = (w & MASK) + ((1 << 52) if exp else 0)
    power = max(exp, 1) - 1075
    return (-1 if w >> 63 else 1) * Fraction(mantissa) * Fraction(2)**power


def bits(x):
    return int.from_bytes(struct.pack('>d', x), 'big')


def representable(x):
    try:
        return decode(bits(float(x))) == x
    except OverflowError:
        return False


def expected(op, words):
    values = tuple(map(decode, words))
    if None in values:
        return None
    if len(values) == 2:
        a, b = values
        if op == 'add': return [a + b]
        if op == 'sub': return [a - b]
        if op == 'mul': return [a * b]
        if op == 'div': return [a / b] if b else None
        if op == 'square': return [a*a, 2*a*b, 2*a, 2*b]
        if op == 'reciprocal': return [1/a, -b/a**2, -1/a**2, 2*b/a**3] if a else None
    a, b, da, db = values
    if op == 'add': return [a+b, da+db, 1, 1, 0, 0]
    if op == 'sub': return [a-b, da-db, 1, -1, 0, 0]
    if op == 'mul': return [a*b, da*b+a*db, b, a, db, da]
    if op == 'div':
        return [a/b, da/b-a*db/b**2, 1/b, -a/b**2, -db/b**2,
                -da/b**2+2*a*db/b**3] if b else None
    raise ValueError(op)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('probe', type=Path)
    p.add_argument('--random', type=int, default=400)
    p.add_argument('--output', type=Path)
    args = p.parse_args()
    rng = random.Random(20261209)
    edges = [0, 1 << 63, 1, 2, MASK, 1 << 52, (2046 << 52)|MASK,
             2047 << 52, (2047 << 52)|1, bits(1.), bits(-1.), bits(3.)]
    cases = []
    for op in ('add', 'sub', 'mul', 'div'):
        cases.extend((op, (a, b)) for a in edges for b in edges)
        for _ in range(args.random):
            a = rng.getrandbits(64)
            b = rng.choice([rng.getrandbits(64), bits(1.), bits(-1.), 0, a])
            cases.append((op, (a, b)))
            small = tuple(bits(rng.randint(-64, 64)*2.**rng.randint(-12, 12)) for _ in range(4))
            cases.append((op, small))
            cases.append((op, (a, b, bits(1.), bits(-1.))))
    for op in ('square', 'reciprocal'):
        cases.extend((op, (a, b)) for a in edges for b in edges)
        for _ in range(args.random):
            cases.append((op, (bits(rng.choice([-1., 1.])*2.**rng.randint(-300, 300)),
                               bits(rng.randint(-8, 8)))))
            cases.append((op, (rng.getrandbits(64), rng.getrandbits(64))))
    data = ''.join(op+' '+ ' '.join(map(str, w))+'\n' for op, w in cases)
    run = subprocess.run([str(args.probe.resolve())], input=data, text=True, capture_output=True, check=True, timeout=120)
    lines = run.stdout.splitlines()
    if len(lines) != len(cases): raise ValueError('probe response count mismatch')
    counts = Counter()
    for (op, w), line in zip(cases, lines, strict=True):
        target = expected(op, w)
        counts['requests'] += 1
        if line == 'none':
            counts['rejected'] += 1
            if target is not None and all(representable(x) for x in target):
                counts['conservative_rejections'] += 1
                if len(w) == 2 and op in ('mul', 'div'):
                    raise ValueError(f'unexpected exact primitive rejection {op} {w}')
            continue
        actual = list(map(decode, map(int, line.split())))
        if target is None or actual != target:
            raise ValueError(f'wrong exact result {op} {w}: {actual} != {target}')
        counts['accepted'] += 1
        counts['exact_coordinates'] += len(actual)
    report = dict(counts, status='passed', seed=20261209)
    print(json.dumps(report, indent=2))
    if args.output: args.output.write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
