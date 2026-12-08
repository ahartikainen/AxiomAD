#!/usr/bin/env python3
"""Independent exact-dyadic audit of represented augmented QR data.

Input is JSON lines of binary64 words, exported from the native optimizer's
factor report. This checks only fixed-data Gram discrepancy, not provenance,
subsequent evaluation rounding, or a full graph output tolerance.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import struct
import math


def decode(word):
    if type(word) is not int or not 0 <= word < 2**64:
        raise ValueError('invalid binary64 word')
    number = struct.unpack('>d', struct.pack('>Q', word))[0]
    if not math.isfinite(number):
        raise ValueError('nonfinite binary64 word')
    return Fraction(number)


def check_record(record):
    n, p = record['rows'], record['cols']
    if (type(n) is not int or type(p) is not int or not 1 <= p <= 32
            or not p + 1 < n or n * (p + 1)**2 > 20_000_000):
        raise ValueError('invalid shape or work limit')
    m = p + 1
    bound = decode(record['bound_word'])
    if bound < 0:
        raise ValueError('negative error budget')

    def columns(matrix, y, rows):
        if len(matrix) != rows * p or len(y) != rows:
            raise ValueError('shape mismatch')
        matrix = [decode(a) for a in matrix]
        return [matrix[j::p] for j in range(p)] + [[decode(a) for a in y]]

    a = columns(record['matrix'], record['y'], n)
    b = columns(record['factor_matrix'], record['factor_y'], m)
    maximum = Fraction(0)
    for j in range(m):
        for k in range(j, m):
            original = sum(x*y for x, y in zip(a[j], a[k]))
            compressed = sum(x*y for x, y in zip(b[j], b[k]))
            maximum = max(maximum, abs(original - compressed))
    return {'rows': n, 'cols': p, 'entries': m*(m+1)//2,
            'passed': maximum <= bound,
            'bound': float(bound), 'max_exact_error_approx': float(maximum)}


def check_file(path):
    rows = [check_record(json.loads(line)) for line in Path(path).read_text().splitlines() if line.strip()]
    if not rows:
        raise ValueError('empty certificate')
    return {'passed': all(r['passed'] for r in rows), 'records': rows,
            'checked_entries': sum(r['entries'] for r in rows)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    args = parser.parse_args()
    result = check_file(args.path)
    print(json.dumps(result, indent=2))
    return 0 if result['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
