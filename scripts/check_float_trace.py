#!/usr/bin/env python3
"""Independent exact-rational RNE checker for the Rust float_trace probe.

This is a test oracle, not a Lean theorem about Rust/LLVM. The square-root
check uses squared exact midpoints and does not call host floating arithmetic.
NaN payloads are intentionally not specified. All inputs must be finite.
"""

import argparse
from collections import Counter
import csv
from fractions import Fraction
import json
from pathlib import Path


FORMATS = {32: (23, 8), 64: (52, 11)}


def pow2(e):
    return Fraction(1 << e) if e >= 0 else Fraction(1, 1 << -e)


def fields(bits, w):
    f, e = FORMATS[bits]
    if not 0 <= w < 1 << bits:
        raise ValueError(f'word outside binary{bits}: {w}')
    return w >> (bits - 1), (w >> f) & ((1 << e) - 1), w & ((1 << f) - 1)


def decode(bits, w):
    f, e = FORMATS[bits]
    s, exp, frac = fields(bits, w)
    if exp == (1 << e) - 1:
        return None
    bias = (1 << (e - 1)) - 1
    significand = ((1 << f) | frac) if exp else frac
    return (-1 if s else 1) * significand * pow2((exp or 1) - bias - f)


def inf_word(bits, sign):
    f, e = FORMATS[bits]
    return (sign << (bits - 1)) | (((1 << e) - 1) << f)


def is_nan(bits, w):
    _, exp, frac = fields(bits, w)
    return exp == (1 << FORMATS[bits][1]) - 1 and frac != 0


def round_rne(bits, exact, zero_sign=0):
    """Integer quotient/remainder rounding, including underflow and overflow."""
    if exact == 0:
        return zero_sign << (bits - 1)
    s = int(exact < 0)
    x = abs(exact)
    f, eb = FORMATS[bits]
    bias = (1 << (eb - 1)) - 1
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if x < pow2(exponent):
        exponent -= 1
    if exponent > bias:
        return inf_word(bits, s)
    exponent = max(exponent, 1 - bias)
    scaled = x / pow2(exponent - f)
    m, rem = divmod(scaled.numerator, scaled.denominator)
    twice = 2 * rem
    if twice > scaled.denominator or (twice == scaled.denominator and m & 1):
        m += 1
    if m == 1 << (f + 1):
        exponent += 1
        m >>= 1
    if exponent > bias:
        return inf_word(bits, s)
    exp_bits = exponent + bias if m >= 1 << f else 0
    fraction = m & ((1 << f) - 1)
    return (s << (bits - 1)) | (exp_bits << f) | fraction


def sqrt_matches(bits, a, x, out):
    sign = fields(bits, a)[0]
    if x < 0:
        return is_nan(bits, out)
    if x == 0:
        return out == sign << (bits - 1)
    y = decode(bits, out)
    if y is None or y <= 0 or fields(bits, out)[0]:
        return False
    prev, nxt = decode(bits, out - 1), decode(bits, out + 1)
    if prev is None or nxt is None:
        return False
    low, high = ((prev + y) / 2) ** 2, ((nxt + y) / 2) ** 2
    return low < x < high or (not out & 1 and x in (low, high))


def check_row(bits, op, a, b, c, out):
    x, y, z = (decode(bits, w) for w in (a, b, c))
    if None in (x, y, z):
        raise ValueError('nonfinite input outside probe contract')
    sa, sb, sc = (fields(bits, w)[0] for w in (a, b, c))
    if op == 'sqrt':
        return sqrt_matches(bits, a, x, out)
    if op in ('cast32', 'cast64'):
        return out == round_rne(int(op[4:]), x, sa)
    if op == 'add':
        exact, zero_sign = x + y, sa & sb if x == y == 0 else 0
    elif op == 'sub':
        exact, zero_sign = x - y, sa & (1 - sb) if x == y == 0 else 0
    elif op == 'mul':
        exact, zero_sign = x * y, sa ^ sb
    elif op == 'div':
        if y == 0:
            return is_nan(bits, out) if x == 0 else out == inf_word(bits, sa ^ sb)
        exact, zero_sign = x / y, sa ^ sb
    elif op == 'fma':
        exact = x * y + z
        zero_sign = (sa ^ sb) & sc if x * y == z == 0 else 0
    else:
        raise ValueError(f'unsupported operation: {op}')
    return out == round_rne(bits, exact, zero_sign)


def check_file(path):
    counts = Counter()
    exceptions = Counter()
    bad = []
    with path.open(newline='') as file:
        reader = csv.DictReader(file)
        if reader.fieldnames != ['bits', 'op', 'a', 'b', 'c', 'out']:
            raise ValueError('unexpected trace columns')
        for i, row in enumerate(reader, 2):
            bits, op = int(row['bits']), row['op']
            a, b, c, out = (int(row[k]) for k in ('a', 'b', 'c', 'out'))
            dest = int(op[4:]) if op.startswith('cast') else bits
            counts[f'{bits}:{op}'] += 1
            if decode(dest, out) is None:
                exceptions[f'{bits}:{op}'] += 1
            if not check_row(bits, op, a, b, c, out):
                bad.append({'line': i, **row})
    if not counts:
        raise ValueError('empty trace')
    return dict(rows=sum(counts.values()), counts=dict(counts),
                nonfinite_results=dict(exceptions), mismatches=bad, passed=not bad)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trace', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = check_file(args.trace)
    text = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')
    return int(not report['passed'])


if __name__ == '__main__':
    raise SystemExit(main())
