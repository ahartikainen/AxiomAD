#!/usr/bin/env python3
"""Independent rational oracle for the checked arithmetic JSON regression.

This checks fixture results, not the general native refinement theorem. The
actual extracted Rust admission and Lean radius checker run in the adapter.
"""
import argparse
import json
from fractions import Fraction
from pathlib import Path

from check_float_trace import check_row, decode, fields, pow2


def expected_radii(request):
    """Independent oracle on the supported positive fixture, using Fractions."""
    words = request['words']
    rows = request['rows']
    n = len(request['inputs'])
    if n == 0 or len(words) != n + len(rows) or words[:n] != request['inputs']:
        return None
    if not request['indices'] or len(request['indices']) != len(request['outputs']):
        return None
    if any(not 0 <= i < len(words) or words[i] != y
           for i, y in zip(request['indices'], request['outputs'])):
        return None
    values = [decode(64, w) for w in words]
    if any(x is None for x in values):
        return None
    rs = [Fraction(0)] * n
    def product(a, b, ea, eb):
        return (abs(a) + ea) * (abs(b) + eb) - abs(a) * abs(b)
    def quotient(a, b, ea, eb):
        # Algebraically identical to the proved bound, but expressed as
        # the expansion of a division perturbation rather than the Lean formula.
        if abs(b) <= eb:
            return None
        return (ea * abs(b) + abs(a) * eb) / (abs(b) * (abs(b) - eb))
    for i, (op, ia, ib, ic) in enumerate(rows, n):
        if not (0 <= op <= 8 and all(0 <= j < i for j in (ia, ib, ic))):
            return None
        a, b = values[ia], values[ib]
        ea, eb, ec = rs[ia], rs[ib], rs[ic]
        wa, wb, wc = words[ia], words[ib], words[ic]
        out = words[i]
        if op == 0:
            valid = out == wa ^ (1 << 63)
            delta = ea
        elif op == 1:
            valid = check_row(64, 'mul', wa, wa, 0, out)
            delta = product(a, a, ea, ea)
        elif op == 2:
            valid = a != 0 and check_row(64, 'div', 0x3ff0000000000000, wa, 0, out)
            delta = quotient(Fraction(1), a, Fraction(0), ea)
        elif op in (3, 4):
            valid = check_row(64, ('add' if op == 3 else 'sub'), wa, wb, 0, out)
            delta = ea + eb
        elif op == 5:
            valid = check_row(64, 'mul', wa, wb, 0, out)
            delta = product(a, b, ea, eb)
        elif op == 6:
            valid = b != 0 and check_row(64, 'div', wa, wb, 0, out)
            delta = quotient(a, b, ea, eb)
        elif op == 7:
            valid = a > 0 and check_row(64, 'sqrt', wa, 0, 0, out)
            delta = ea / min(1, a) if a > ea else None
        else:
            valid = check_row(64, 'fma', wa, wb, wc, out)
            delta = product(a, b, ea, eb) + ec
        if not valid or delta is None:
            return None
        _, exp, _ = fields(64, out)
        rs.append(delta + pow2(max(exp, 1) - 1023 - 53))
    return rs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('requests', type=Path)
    parser.add_argument('results', type=Path)
    args = parser.parse_args()
    requests = json.loads(args.requests.read_text())
    results = json.loads(args.results.read_text())
    if len(requests) != len(results):
        raise ValueError('wrong result count')
    accepted = 0
    radii = 0
    for i, (request, result) in enumerate(zip(requests, results)):
        expected = expected_radii(request)
        if result['accepted'] != (expected is not None):
            raise ValueError(f'wrong fixture decision at {i}')
        if expected is not None:
            actual = [Fraction(int(n), int(d)) for n, d in result['radii']]
            if actual != expected:
                raise ValueError(f'wrong exact radii at {i}')
            accepted += 1
            radii += len(actual)
    if accepted == 0 or accepted == len(requests):
        raise ValueError('fixture must contain both acceptance and rejection')
    print(json.dumps({'fixtures': len(requests), 'accepted': accepted,
                      'rejected': len(requests) - accepted, 'radii_equal': radii}))


if __name__ == '__main__':
    main()
