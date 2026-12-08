#!/usr/bin/env python3
"""Independent exact-rational oracle for finite half storage.

The encoder searches the monotone table of exact representable values. It
never uses the Rust encoder's bit-shift algorithm or host floating rounding.
The decoder is checked on every 16-bit word, preserving signed zeros and
infinities. NaN payload preservation is deliberately outside this contract.
"""
import argparse
import bisect
from collections import Counter
import csv
from fractions import Fraction
import json
from pathlib import Path
from functools import lru_cache

FORMATS = {'f16': (10, 5), 'bf16': (7, 8), 'f64': (52, 11)}


def parts(fmt, word):
    f, e = FORMATS[fmt]
    if not 0 <= word < 1 << (1+f+e):
        raise ValueError('word out of range')
    sign = word >> (f+e)
    exponent = (word >> f) & ((1 << e)-1)
    mantissa = word & ((1 << f)-1)
    if exponent == (1 << e)-1:
        return ('nan' if mantissa else 'inf', sign, None)
    bias = (1 << (e-1))-1
    power = (exponent or 1)-bias-f
    magnitude = Fraction(mantissa+(1 << f if exponent else 0))
    magnitude *= Fraction(2)**power
    return ('finite', sign, -magnitude if sign else magnitude)


@lru_cache(maxsize=2)
def table(fmt):
    f, e = FORMATS[fmt]
    stop = ((1 << e)-1) << f
    values = tuple(parts(fmt, word)[2] for word in range(stop))
    threshold = values[-1]+(values[-1]-values[-2])/2
    return values, threshold


def reference_round(fmt, source):
    kind, sign, x = parts('f64', source)
    if kind != 'finite':
        return None
    x = abs(x)
    values, threshold = table(fmt)
    if x >= threshold:
        return None
    high = bisect.bisect_left(values, x)
    if high == 0:
        word = 0
    elif high == len(values):
        word = high-1
    else:
        lo = high-1
        dl, dh = x-values[lo], values[high]-x
        word = lo if dl < dh or (dl == dh and lo % 2 == 0) else high
    return word | (sign << 15)


def check_file(path):
    counts = Counter()
    bad = []
    with path.open(newline='') as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != ['format', 'op', 'input', 'output']:
            raise ValueError('invalid trace header')
        for line, row in enumerate(reader, 2):
            fmt, op = row['format'], row['op']
            if fmt not in ('f16', 'bf16'):
                raise ValueError('invalid storage format')
            word = int(row['input'])
            out = None if row['output'] == 'none' else int(row['output'])
            counts[f'{fmt}:{op}'] += 1
            if op == 'round':
                ok = reference_round(fmt, word) == out
            elif op == 'decode' and out is not None:
                expected = parts(fmt, word)
                actual = parts('f64', out)
                ok = actual[0] == 'nan' if expected[0] == 'nan' else actual == expected
            else:
                raise ValueError('invalid operation or absent decode result')
            if not ok:
                bad.append({'line': line, **row})
    if not counts:
        raise ValueError('empty trace')
    return {'counts': dict(counts), 'rows': sum(counts.values()), 'mismatches': bad, 'passed': not bad}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trace', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = check_file(args.trace)
    text = json.dumps(report, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')
    return int(not report['passed'])


if __name__ == '__main__':
    raise SystemExit(main())
